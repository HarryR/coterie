-- Render Markdown heading links with the section and page of this PDF.
-- A [!key]: URL "description" definition also footnotes the URL on first use.
function Pandoc(doc)
  if FORMAT ~= "latex" then return doc end

  local headings, references, seen = {}, {}, {}
  local appendix = false
  -- Collect headings in document order, including those inside layout divs.
  doc:walk({
    traverse = "topdown",
    RawBlock = function(block)
      if (block.format == "tex" or block.format == "latex") and
          block.text:match("^%s*\\appendix%s*$") then
        appendix = true
      end
    end,
    Header = function(header)
      if not header.classes:includes("unnumbered") then
        headings[header.identifier] = appendix and header.level == 2 and "Appendix~" or "\\S"
      end
    end,
  })

  -- Pandoc resolves reference definitions to URLs before running Lua filters.
  for _, path in ipairs(PANDOC_STATE.input_files) do
    local file = io.open(path, "r")
    if file then
      for line in file:lines() do
        local key, url, rest = line:match('^%s*%[!([%w%.%-]+)%]:%s+(%S+)(.*)$')
        if key then
          url = url:match("^<(.*)>$") or url
          references[url] = {key = key, title = rest:match('^%s*"([^"]*)"%s*$')}
        end
      end
      file:close()
    end
  end

  return doc:walk({Link = function(link)
    local id = link.target:match("^#([%w%-]+)$")
    if PANDOC_WRITER_OPTIONS.number_sections and headings[id] then
      -- The surrounding Markdown link supplies one clickable area. LaTeX
      -- resolves both starred references after pagination, including appendices.
      link.content = {pandoc.RawInline("latex",
        headings[id] .. "\\ref*{" .. id .. "}, p.\\,\\pageref*{" .. id .. "}")}
      return link
    end

    local ref = references[link.target]
    if ref then
      link.title = ""
      if seen[ref.key] then return link end
      seen[ref.key] = true
      local note = pandoc.Inlines(ref.key .. ":")
      note:insert(pandoc.Space())
      if ref.title then
        note:extend(pandoc.Inlines(ref.title .. " —"))
        note:insert(pandoc.Space())
      end
      note:insert(pandoc.Link({pandoc.Str(link.target)}, link.target))
      return {link, pandoc.Note({pandoc.Para(note)})}
    end
  end})
end
