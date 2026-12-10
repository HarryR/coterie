-- Pandoc emits longtables, which require the full page width. Keep them
-- in reading order and resume the two-column text after each one.
local function latex(s)
  return pandoc.RawBlock('latex', s)
end

function Pandoc(doc)
  doc.meta['header-includes'] = pandoc.MetaBlocks({
    latex([[\usepackage{multicol}
\setlength{\columnsep}{7mm}]]),
  })
  local blocks = pandoc.Blocks({})
  local in_columns = false
  for i, block in ipairs(doc.blocks) do
    local following = doc.blocks[i + 1]
    local label = block.t == 'Header' or (block.t == 'Para' and
        #block.content == 1 and block.content[1].t == 'Strong')
    local table_heading = label and following and following.t == 'Table'
    local wants_columns = block.t ~= 'Table' and not table_heading
    if wants_columns ~= in_columns then
      blocks:insert(latex(wants_columns and [[\begin{multicols}{2}]] or [[\end{multicols}]]))
      in_columns = wants_columns
    end
    blocks:insert(block)
  end
  if in_columns then
    blocks:insert(latex([[\end{multicols}]]))
  end
  doc.blocks = blocks
  return doc
end
