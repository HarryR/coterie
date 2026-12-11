(* The first scalar response for relation (a) protects a simulator programming
   the main proof oracle, even after the caller chooses the application tag. *)
require import AllCore List Distr FMap FSet StdOrder.
require import MessageBinding OracleTable.
import G2 ScalarAction ScalarAction.ZModE.

type fields, tag, rest.
(* The anchor components and the rest of the public statement. *)
type statement = group * group * group list * fields.
type query = statement * tag * group * rest.
type cache = (query, exp) fmap.

op input (st : statement) (m : tag) (base anchor : group) (c : exp)
         (more : exp -> rest) (z : exp) : query =
  (st, m, base ^ z / anchor ^ c, more z).

lemma input_injective st m a anchor c more : a <> zero =>
  injective (input st m (g ^ a) anchor c more).
proof.
  move=> ha x y @/input h.
  have eqpt : (g ^ a) ^ x / anchor ^ c = (g ^ a) ^ y / anchor ^ c by smt().
  have eqpow : (g ^ a) ^ x = (g ^ a) ^ y by apply (mulIc (G2.inv (anchor ^ c))); exact eqpt.
  rewrite -!expM -pow_bij in eqpow.
  exact (F.mulfI a ha _ _ eqpow).
qed.

lemma program_hit st m a anchor c more (seen : cache) : a <> zero =>
  mu Uniform.dt (fun z => input st m (g ^ a) anchor c more z \in seen)
      <= (card (fdom seen))%r * (1%r / G2.order%r).
proof.
  move=> ha; apply table_hit.
  + exact (input_injective _ _ _ _ _ _ ha).
  + have := Uniform.dt1E zero; smt(ge0_mu).
  by move=> z; rewrite Uniform.dt1E.
qed.

module Program = {
  proc attempt(st : statement, m : tag, base anchor : group,
               more : exp -> exp -> rest, seen : cache) = {
    var c, z, k;
    c <$ Uniform.dt;
    z <$ Uniform.dt;
    k <- input st m base anchor c (more c) z;
    return if k \in seen then None else Some (k, c, seen.[k <- c]);
  }
}.

lemma program_abort st0 m0 a anchor0 more0 seen0 &m : a <> zero =>
  Pr[Program.attempt(st0,m0,g^a,anchor0,more0,seen0) @ &m : res = None] <=
    (card (fdom seen0))%r * (1%r / G2.order%r).
proof.
  move=> ha; byphoare (_ : base = g^a /\ seen = seen0 ==> _) => //.
  proc; wp; rnd (fun z => input st m base anchor c (more c) z \in seen);
    rnd; skip; progress.
  + by apply program_hit.
  smt().
qed.
