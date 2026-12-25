import OAI.Proofs
import OAI.PartTable
import OAI.Part1
import OAI.Part2
import OAI.Part3
import OAI.Part4
import OAI.Part5
import OAI.Part6

/-!
# The final form of the proof

The score counts every distinct subterm of the proof once. `OAI.Draft` proves the theorem and
simplifies the proof. The final form states the same declarations with shorter terms:

* abbreviations, that is closed functions for arrangements of functions that occur often;
* local names for terms that recur below different numbers of binders, and unused local
  definitions around a term that make it equal to a copy further inside;
* parameters and local names in an order that makes more terms equal;
* another form of a proof, or another proof of the same proposition, where that is cheaper, and
  calls of the calculator in `OAI.Arith` in the place of long proofs by calculation.

A search that takes hours found it. Its result is recorded in `OAI.Part1`, `OAI.Part2`, …
relative to the draft: only terms that the draft does not have are written there. This file
reads them and states the declarations. The build does not run a kernel on the result. The
kernels that check the export do, and a mistake in the record cannot pass there.

A term is written in postfix order. A character stands for an operation on the last terms,
for a variable, for a subterm of the draft, or for an earlier term that occurs once more.
-/

namespace ShortFLT.Replay
open Lean ShortFLT.Proofs

/-! ### The terms of the draft

A node is a number: four bits for the kind of the term, then two numbers for its parts.
Kinds: 0 bound variable, 1 sort, 2 constant, 3 application, 4 lambda, 5 function type,
6 let (type, and a node of kind 9 for value and body), 7 projection, 8 literal. -/

@[inline] def pack (t a b : Nat) : Nat := t ||| (a <<< 4) ||| (b <<< 33)
@[inline] def kind (k : Nat) : Nat := k &&& 15
@[inline] def fst (k : Nat) : Nat := (k >>> 4) &&& 536870911
@[inline] def snd (k : Nat) : Nat := k >>> 33

/-- The distinct subterms of some terms. The number 0 is not used. -/
structure Graph where
  key : Array Nat := #[0]
  number : Std.HashMap Nat Nat := {}
  leaves : Array Expr := #[]
  leafNumber : Std.HashMap Expr Nat := {}

def Graph.node (g : Graph) (k : Nat) : Nat × Graph :=
  match g.number[k]? with
  | some i => (i, g)
  | none =>
    let i := g.key.size
    (i, { g with key := g.key.push k, number := g.number.insert k i })

/-- A sort, a constant, a literal, or the field name of a projection. -/
def Graph.leaf (g : Graph) (e : Expr) : Nat × Graph :=
  match g.leafNumber[e]? with
  | some i => (i, g)
  | none =>
    let i := g.leaves.size
    (i, { g with leaves := g.leaves.push e, leafNumber := g.leafNumber.insert e i })

unsafe def addrImpl (e : Expr) : Nat := (ptrAddrUnsafe e).toNat

/-- The address of an expression. The terms of the draft stay alive while it is read. -/
@[implemented_by addrImpl] opaque addr (e : Expr) : Nat

/-- The node for a term whose parts have the numbers in `done`. -/
def Graph.make (g : Graph) (done : Std.HashMap Nat Nat) (e : Expr) : Nat × Graph :=
  let find (e : Expr) : Nat := done.getD (addr e) 0
  match e with
  | .app a b => g.node (pack 3 (find a) (find b))
  | .lam _ a b _ => g.node (pack 4 (find a) (find b))
  | .forallE _ a b _ => g.node (pack 5 (find a) (find b))
  | .letE _ a v b _ =>
    let (p, g) := g.node (pack 9 (find v) (find b))
    g.node (pack 6 (find a) p)
  | .proj s i x =>
    let (l, g) := g.leaf (.proj s i (.sort .zero))
    g.node (pack 7 l (find x))
  | .mdata _ x => (find x, g)
  | .bvar i => g.node (pack 0 i 0)
  | _ =>
    let t := match e with | .sort _ => 1 | .const .. => 2 | _ => 8
    let (l, g) := g.leaf e
    g.node (pack t l 0)

/-- Read the terms on the stack `st`. The numbers of finished terms are in `done`. -/
partial def Graph.load (st : Array Expr) (done : Std.HashMap Nat Nat) (g : Graph) :
    Std.HashMap Nat Nat × Graph :=
  if st.size == 0 then (done, g) else
  let e := st.back!
  if done.contains (addr e) then load st.pop done g else
  let parts := match e with
    | .app a b | .lam _ a b _ | .forallE _ a b _ => #[a, b]
    | .letE _ a v b _ => #[a, v, b]
    | .proj _ _ x | .mdata _ x => #[x]
    | _ => #[]
  let parts := parts.filter fun e => !done.contains (addr e)
  if parts.size > 0 then load (st ++ parts) done g else
  let (i, g) := g.make done e
  load st.pop (done.insert (addr e) i) g

/-- Put the parts of a node on a stack. -/
@[inline] def pushKids (st : Array Nat) (k : Nat) : Array Nat :=
  match kind k with
  | 3 | 4 | 5 | 6 | 9 => (st.push (fst k)).push (snd k)
  | 7 | 10 => st.push (snd k)
  | _ => st

/-- Number the nodes below `st`, the right part of a term before the left one. A checksum of
the kinds makes sure that this is the draft for which the final form was recorded. -/
partial def count (key : Array Nat) (st : Array Nat) (seen : Array Bool) (out : Array Nat)
    (sum : Nat) : Array Nat × Nat :=
  if st.size == 0 then (out, sum) else
  let e := st.back!
  let st := st.pop
  if seen[e]! then count key st seen out sum else
  let k := key[e]!
  let seen := seen.set! e true
  let st := pushKids st k
  if kind k == 9 then count key st seen out sum else
  count key st seen (out.push e) ((sum * 31 + kind k + 1) % 1000000007)

/-- The declarations of the project, with those of the current file. -/
def declarations (env : Environment) : Store := Id.run do
  let mut store : Store := {}
  for m in env.header.moduleNames, md in env.header.moduleData do
    if [`OAI, `Factor, `Endgame, `Height, `FLT, `ShortFLT].contains m.getRoot then
      for c in md.constants do store := store.insert c.name c
  for (n, c) in env.constants.map₂ do store := store.insert n c
  return store

/-- The terms of a declaration: the types of an inductive type and its constructors, or the
type and the value. -/
def termsOf (p : Store) (n : Name) : Array Expr :=
  match p[n]! with
  | .inductInfo a => #[a.type] ++ (a.ctors.map fun k => p[k]!.type).toArray
  | .thmInfo a => #[a.type, a.value]
  | .defnInfo a => #[a.type, a.value]
  | .opaqueInfo a => #[a.type, a.value]
  | _ => #[]

/-- The name of a universe parameter, by position. -/
def levelName (i : Nat) : Name := (`u).appendIndexAfter i

/-! ### Reading the record -/

/-- A number for a name, from the bytes of its components. -/
def code : Name → Nat
  | .anonymous => 1
  | .str p s => part (code p) s
  | .num p i => part (code p) (toString i)
where
  part (h : Nat) (s : String) : Nat :=
    let step (a b : Nat) := (131 * a + b) % 281474976710656
    s.toUTF8.foldl (fun a b => step a b.toNat) (step h 46)

/-- The value of a character: the printable ones without the quotation mark and the backslash. -/
@[inline] def digit (b : UInt8) : Nat :=
  let c := b.toNat
  if c > 92 then c - 35 else if c > 34 then c - 34 else 0

/-- The term of a node of the draft. -/
partial def term (g : Graph) (e : Nat) (memo : Array (Option Expr)) :
    Expr × Array (Option Expr) :=
  match memo[e]! with
  | some x => (x, memo)
  | none =>
    let k := g.key[e]!
    let done (x : Expr) (memo : Array (Option Expr)) := (x, memo.set! e (some x))
    match kind k with
    | 10 =>
      let (x, memo) := term g (snd k) memo
      done x memo
    | 0 => done (.bvar (fst k)) memo
    | 3 =>
      let (a, memo) := term g (fst k) memo
      let (b, memo) := term g (snd k) memo
      done (.app a b) memo
    | 4 =>
      let (a, memo) := term g (fst k) memo
      let (b, memo) := term g (snd k) memo
      done (.lam `x a b .default) memo
    | 5 =>
      let (a, memo) := term g (fst k) memo
      let (b, memo) := term g (snd k) memo
      done (.forallE `x a b .default) memo
    | 6 =>
      let p := g.key[snd k]!
      let (a, memo) := term g (fst k) memo
      let (v, memo) := term g (fst p) memo
      let (b, memo) := term g (snd p) memo
      done (.letE `x a v b false) memo
    | 7 =>
      let (x, memo) := term g (snd k) memo
      match g.leaves[fst k]! with
      | .proj s i _ => done (.proj s i x) memo
      | y => done y memo
    | _ => done g.leaves[fst k]! memo

/-- Add or remove references, charging a node only once. The leaves other than
variables are free here, since eta reduction can only remove them. -/
partial def refs (g : Graph) (add : Bool) (st rc : Array Nat) (cost : Nat) : Array Nat × Nat :=
  if st.isEmpty then (rc, cost) else
  let i := st.back!
  let n := rc[i]!
  let rc := rc.set! i (if add then n + 1 else n - 1)
  if n != (if add then 0 else 1) then refs g add st.pop rc cost else
  let k := g.key[i]!
  let p := match kind k with | 0 => 5 | 3 | 4 | 5 => 9 | 6 | 7 => 13 | _ => 0
  refs g add (pushKids st.pop k) rc (if add then cost + p else cost - p)

/-- After replay, try whole telescopes of eta reductions. A node of kind 10
points to its shorter replacement. Keep every node of every statement fixed. -/
def shorten (xs : Array Expr) (proofs : Std.HashSet Nat) : Array Expr := Id.run do
  let (ids, g) := Graph.load xs {} {}
  let roots := xs.map fun x => ids[addr x]!
  let mut fixed := Array.replicate g.key.size none
  for i in [0:roots.size] do
    unless proofs.contains i do fixed := (term g roots[i]! fixed).2
  let mut memo := fixed
  let mut candidates := #[]
  for e in [1:g.key.size] do
    if kind g.key[e]! != 4 || fixed[e]!.isSome then continue
    let (v, m) := term g e memo
    memo := m
    let w := ShortFLT.Proofs.etaReduce v
    unless v == w do candidates := candidates.push (e, w)
  if candidates.isEmpty then return xs
  let (idx, g) := Graph.load (candidates.map Prod.snd) {} g
  let (rc, cost) := refs g true roots (Array.replicate g.key.size 0) 0
  let mut g := g
  let mut rc := rc
  let mut cost := cost
  for (e, w) in candidates do
    if rc[e]! == 0 then continue
    let target := idx[addr w]!
    let kids := pushKids #[] g.key[e]!
    let (r, c) := refs g true #[target] rc cost
    let (r, c) := refs g false kids r (c - 9)
    rc := r
    if c < cost then
      g := { g with key := g.key.set! e (pack 10 0 target) }
      cost := c
    else
      let (r, c) := refs g true kids rc (c + 9)
      rc := (refs g false #[target] r c).1
  fixed := fixed ++ Array.replicate (g.key.size - fixed.size) none
  let mut out := xs
  for i in proofs do
    let (x, m) := term g roots[i]! fixed
    fixed := m
    out := out.set! i x
  return out

/-- What the decoder looks things up in. -/
structure Tables where
  text : ByteArray
  g : Graph
  nodes : Array Nat
  extra : Array Expr
  fields : Array (Name × Nat)
  /-- How many characters stand for variables, for references of growing length to earlier
  terms, and for references to the draft. -/
  sizes : Array Nat

/-- Read all terms. `st` holds the terms in progress, `tab` those that occur again. -/
partial def read (t : Tables) (pos : Nat) (last : Nat) (st tab out : Array Expr)
    (memo : Array (Option Expr)) : Array Expr :=
  if pos ≥ t.text.size then out else
  let at_ (i : Nat) := digit (t.text.get! (pos + i))
  let two (i : Nat) := at_ i * 92 + at_ (i + 1)
  let four (i : Nat) := two i * 8464 + two (i + 2)
  let c := at_ 0
  let push (pos : Nat) (st : Array Expr) (x : Expr) (keep : Bool) :=
    read t pos last (st.push x) (if keep then tab.push x else tab) out memo
  if c < 8 then
    let b := st.back!
    let st := st.pop
    let a := st.back!
    let st := st.pop
    match c >>> 1 with
    | 0 => push (pos + 1) st (.app a b) (c % 2 == 1)
    | 1 => push (pos + 1) st (.lam `x a b .default) (c % 2 == 1)
    | 2 => push (pos + 1) st (.forallE `x a b .default) (c % 2 == 1)
    | _ =>
      let ty := st.back!
      push (pos + 1) st.pop (.letE `x ty a b false) (c % 2 == 1)
  else if c == 8 then read t (pos + 1) last st.pop tab (out.push st.back!) memo
  else if c == 9 then
    let v := two 1
    let (s, i) := t.fields[v / 2]!
    push (pos + 3) st.pop (.proj s i st.back!) (v % 2 == 1)
  else if c == 10 then
    let v := at_ 1 * 8464 + two 2
    push (pos + 4) st t.extra[v / 2]! (v % 2 == 1)
  else
  let n := t.sizes
  let again (len v : Nat) :=
    read t (pos + len) last (st.push tab[tab.size - 1 - v]!) tab out memo
  let draft (len v : Nat) :=
    let d := v / 2
    let i := if d % 2 == 1 then last - (d + 1) / 2 else last + d / 2
    let (x, memo) := term t.g t.nodes[i]! memo
    read t (pos + len) i (st.push x) (if v % 2 == 1 then tab.push x else tab) out memo
  let c := c - 11
  if c < n[0]! then read t (pos + 1) last (st.push (.bvar c)) tab out memo else
  let c := c - n[0]!
  if c == 0 then read t (pos + 2) last (st.push (.bvar (n[0]! + at_ 1))) tab out memo else
  let c := c - 1
  if c < n[1]! then again 1 c else
  let c := c - n[1]!
  if c < n[2]! then again 2 (n[1]! + c * 92 + at_ 1) else
  let c := c - n[2]!
  if c < n[3]! then again 3 (n[1]! + n[2]! * 92 + c * 8464 + two 1) else
  let c := c - n[3]!
  if c == 0 then again 5 (n[1]! + n[2]! * 92 + n[3]! * 8464 + four 1) else
  let c := c - 1
  if c < n[4]! then draft 2 (c * 92 + at_ 1) else
  let c := c - n[4]!
  if c < n[5]! then draft 3 (n[4]! * 92 + c * 8464 + two 1) else
  draft 5 (n[4]! * 92 + n[5]! * 8464 + four 1)

/-! ### The table of names -/

/-- A name such as `/Nat/rec` or `/_private/A#0/b`, where numbers follow a number sign. -/
def parseName (s : String) : Name :=
  (s.splitOn "/").tail!.foldl (init := .anonymous) fun n p => match p.splitOn "#" with
    | [] => n
    | a :: is => is.foldl (fun n i => .num n i.toNat!) (.str n a)

/-- A universe level in prefix notation. -/
partial def parseLevel (s : List Char) : Level × List Char :=
  match s with
  | 'S' :: s => let (l, s) := parseLevel s; (.succ l, s)
  | 'M' :: s => let (a, s) := parseLevel s; let (b, s) := parseLevel s; (.max a b, s)
  | 'I' :: s => let (a, s) := parseLevel s; let (b, s) := parseLevel s; (.imax a b, s)
  | 'P' :: s =>
    let d := s.takeWhile Char.isDigit
    (.param (levelName (String.ofList d).toNat!), s.drop (d.length + 1))
  | _ :: s => (.zero, s)
  | [] => (.zero, [])

/-- A declaration that the draft does not have. An inductive type is a copy of one from a source
file, and `levels` is the number of its constructors. -/
structure New where
  name : Name
  kind : String
  levels : Nat
  height : Nat
  deriving Inhabited

def New.declaration (d : New) (type value : Expr) : Declaration :=
  let name := d.name
  let levelParams := (List.range d.levels).map levelName
  match d.kind with
  | "thm" => .thmDecl { name, levelParams, type, value }
  | "opaque" => .opaqueDecl { name, levelParams, type, value, isUnsafe := false }
  | _ =>
    let hints := if d.height == 1000000 then .abbrev else .regular d.height.toUInt32
    .defnDecl { name, levelParams, type, value, hints, safety := .safe }

/-- Universe parameters by position. Unlike the functions of Lean this leaves all levels in the
form in which they are written. -/
partial def byPosition (ps : List Name) (e : Expr) : Expr :=
  if ps.isEmpty then e else e.replace fun
    | .const n us => some (.const n (us.map level))
    | .sort l => some (.sort (level l))
    | _ => none
where
  level : Level → Level
    | .succ l => .succ (level l)
    | .max a b => .max (level a) (level b)
    | .imax a b => .imax (level a) (level b)
    | .param n => .param (levelName (ps.idxOf n))
    | l => l

/-- Substitute one argument only if the result is already in the graph. The depth
records the binders below the application. Stop at closed subterms and cap the work. -/
partial def existing (g : Graph) (ranges : Array Nat) (e v d fuel : Nat) : Nat × Nat :=
  if ranges[e]! ≤ d then (e, fuel) else
  if fuel == 0 then (0, 0) else
  let k := g.key[e]!
  let t := kind k
  let lookup (key : Nat) := g.number.getD key 0
  if t == 0 then
    if fst k > d then (lookup (pack 0 (fst k - 1) 0), fuel - 1)
    else if d == 0 || ranges[v]! == 0 then (v, fuel - 1)
    else if kind g.key[v]! == 0 then (lookup (pack 0 (fst g.key[v]! + d) 0), fuel - 1)
    else (0, 0)
  else
    let (a, left) := if t == 7 then (fst k, fuel - 1)
      else existing g ranges (fst k) v d (fuel - 1)
    if t != 7 && a == 0 then (0, 0) else
    let d := if t == 4 || t == 5 || t == 9 then d + 1 else d
    let (b, left) := existing g ranges (snd k) v d left
    if b == 0 then (0, 0) else (lookup (pack t a b), left)

/-- Find beta and zeta contractions whose results are already present. Moving to a
shallower term, with the node number breaking ties, rules out cycles. -/
def shortcuts (g : Graph) (keep : Array Bool) : Array (Nat × Nat) := Id.run do
  let mut ranges := #[0]
  let mut depth := #[0]
  let mut found := #[]
  for e in [1:g.key.size] do
    let k := g.key[e]!
    let t := kind k
    let r := match t with
      | 0 => fst k + 1
      | 3 | 6 => max ranges[fst k]! ranges[snd k]!
      | 4 | 5 | 9 => max ranges[fst k]! (ranges[snd k]! - 1)
      | 7 => ranges[snd k]!
      | _ => 0
    ranges := ranges.push r
    let h := match t with
      | 3 | 4 | 5 | 6 | 9 => max depth[fst k]! depth[snd k]!
      | 7 => depth[snd k]!
      | _ => 0
    depth := depth.push (h + 1)
    if keep[e]! || (t != 6 && (t != 3 || kind g.key[fst k]! != 4)) then continue
    let p := g.key[if t == 6 then snd k else fst k]!
    let (i, _) := existing g ranges (snd p) (if t == 6 then fst p else snd k) 0 40
    if i != 0 && i != e then found := found.push (e, i)
  let earlier (i j : Nat) := depth[i]! < depth[j]! || depth[i]! == depth[j]! && i < j
  return (found.filter fun (e, i) => earlier i e).qsort fun x y => earlier x.1 y.1

/-- Choose between a let and an application of a lambda. A let costs 13 bytes,
an application 9, and a lambda 9 once for all its callers. Only change proof bodies.
When abstracting a local definition, its body must not depend on the value. -/
def shareBindings (terms : Array Expr) (proof : Array Bool) : Array Expr := Id.run do
  let (done, g) := Graph.load terms.reverse {} {}
  let roots := terms.map fun e => done.getD (addr e) 0
  let n := g.key.size
  -- Mark everything that is also used by a statement or a definition.
  let mut keep := Array.replicate n false
  let mut uses := Array.replicate n 0
  for e in roots, ok in proof do
    if !ok then keep := keep.set! e true
    uses := uses.set! e 3
  let mut lets : Std.HashMap Nat Nat := {}
  for i in [1:n] do
    let e := n - i
    let k := g.key[e]!
    if keep[e]! then
      for a in pushKids #[] k do keep := keep.set! a true
    -- Three means that the function cannot be eliminated profitably.
    if kind k == 3 && !keep[e]! then
      uses := (uses.modify (fst k) (· + 1)).set! (snd k) 3
    else
      for a in pushKids #[] k do uses := uses.set! a 3
    if kind k == 6 && !keep[e]! then
      let l := pack 4 (fst k) (snd g.key[snd k]!)
      lets := lets.insert l (lets.getD l 0 + 1)
  -- For each body, decide whether to share one abstraction between all the calls.
  let mut memo := Array.replicate n none
  let mut share : Std.HashSet Nat := {}
  for (l, m) in lets do
    let f := g.number.getD l 0
    if f == 0 && m < 3 then continue
    if f != 0 && 4 * (m + uses[f]!) < 9 then continue
    let (b, memo') := term g (snd l) memo
    memo := memo'
    if !b.hasLooseBVar 0 then
      share := share.insert l
    else if f != 0 then
      -- A closed lambda already in the proof is well typed independently of this let.
      let (fn, memo') := term g f memo
      memo := memo'
      if !fn.hasLooseBVars then share := share.insert l
  let smaller := shortcuts g keep
  let mut g := g
  for e in [1:n] do
    if keep[e]! then continue
    let k := g.key[e]!
    if kind k == 3 && uses[fst k]! < 3 then
      let l := g.key[fst k]!
      if kind l != 4 || share.contains l then continue
      let (p, g') := g.node (pack 9 (snd k) (snd l))
      g := { g' with key := g'.key.set! e (pack 6 (fst l) p) }
    else if kind k == 6 then
      let p := g.key[snd k]!
      let l := pack 4 (fst k) (snd p)
      if !share.contains l then continue
      let (f, g') := g.node l
      g := { g' with key := g'.key.set! e (pack 3 f (fst p)) }
  for (e, i) in smaller do g := { g with key := g.key.set! e g.key[i]! }
  let mut out := #[]
  let mut cache := Array.replicate g.key.size none
  for e in roots do
    let (x, cache') := term g e cache
    cache := cache'
    out := out.push x
  return out

/-- State the declarations of the proof `src` again under the name `dest`, with their terms in
the recorded form. -/
def replay (src dest : Name) (text : ByteArray) (table : String) (header : List Nat) :
    CoreM Unit := do
  let store := declarations (← getEnv)
  let names := (arrange store src).sorted
  -- The declarations of the draft in the order of their codes, and their terms.
  let mut decls : Array (Nat × Name) := #[]
  for n in names do
    unless (termsOf store n).isEmpty do
      decls := decls.push (if n == src then 1 else code (n.replacePrefix src .anonymous), n)
  decls := decls.qsort fun a b => a.1 < b.1
  let es := decls.flatMap fun (_, n) =>
    (termsOf store n).map (byPosition store[n]!.levelParams)
  let (done, g) := Graph.load es.reverse {} {}
  let roots := es.map fun e => done.getD (addr e) 0
  let (nodes, sum) := count g.key roots.reverse (Array.replicate g.key.size false) #[0] 7
  unless [nodes.size - 1, sum] == header.take 2 do
    throwError "another draft: {nodes.size - 1} nodes, checksum {sum}"
  -- The new names.
  let mut rename : Std.HashMap Name Name := {}
  for n in names do
    rename := rename.insert n (if n == src then dest else dest ++ n.replacePrefix src .anonymous)
  let g := { g with leaves := g.leaves.map fun (e : Expr) => match e with
    | .const n us => .const (rename.getD n n) us
    | .proj s i x => .proj (rename.getD s s) i x
    | e => e }
  let mut extra := #[]
  let mut fields := #[]
  let mut dropped : Std.HashSet Nat := {}
  let mut order := #[]
  let mut new : Std.HashMap Nat New := {}
  -- The additional declarations and references in the table use the original root.
  -- Give them the same prefix as the other declarations when replaying under a new name.
  let parseName := fun s => (parseName s).replacePrefix `fermatLastTheorem dest
  for l in (table.replace "\n" "").splitOn ";" do
    let ws := l.splitOn ","
    match ws with
    | "D" :: ws => dropped := .ofList (ws.map (·.toNat!))
    | ["A", i, kind, levels, height, n] =>
      new := new.insert i.toNat!
        { name := parseName n, kind, levels := levels.toNat!, height := height.toNat! }
    | "O" :: ws => order := (ws.map (·.toNat!)).toArray
    | "C" :: n :: ls =>
      extra := extra.push (.const (parseName n) (ls.map fun s => (parseLevel s.toList).1))
    | ["T", s] => extra := extra.push (.sort (parseLevel s.toList).1)
    | ["N", s] => extra := extra.push (.lit (.natVal s.toNat!))
    | ["F", n, i] => fields := fields.push (parseName n, i.toNat!)
    | _ => pure ()
  let nodes := nodes.set! 0 0
  let t : Tables := { text, g, nodes, extra, fields, sizes := (header.drop 2).toArray }
  let terms := read t 0 0 #[] #[] #[] (Array.replicate g.key.size none)
  -- The declarations of the final form, with the places of their terms.
  let mut left : Array ((Name ⊕ New) × Nat) := #[]
  let mut size := 0
  for i in [0:decls.size + 1] do
    while new.contains left.size do
      let d := new[left.size]!
      left := left.push (Sum.inr d, size)
      size := size + (if d.kind == "ind" then 1 + d.levels else 2)
    if i < decls.size && !dropped.contains i then
      let (_, n) := decls[i]!
      left := left.push (Sum.inl n, size)
      size := size + (termsOf store n).size
  unless size == terms.size && order.size == left.size do
    throwError "{terms.size} terms for {left.size} declarations"
  let mut proofs : Std.HashSet Nat := {}
  for (d, i) in left do
    let proof := match d with
      | .inl n => (store[n]! matches .thmInfo _)
      | .inr a => a.kind == "thm"
    if proof then proofs := proofs.insert (i + 1)
  let terms := shorten terms proofs
  let mut proof := Array.replicate size false
  for i in proofs do proof := proof.set! i true
  let terms := shareBindings terms proof
  for i in order do
    let some (d, at_) := left[i]? | throwError "unexpected number"
    if let Sum.inr d := d then
      if d.kind == "ind" then
        let some (.inductInfo a) := store[d.name.replacePrefix (dest ++ `base) .anonymous]? |
          throwError "no source for {d.name}"
        unless a.all.length == 1 && a.numNested == 0 && a.ctors.length == d.levels do
          throwError "unsupported inductive block {d.name}"
        let ctors := a.ctors.zipIdx.map fun (k, i) =>
          { name := dest ++ `base ++ k, type := terms[at_ + 1 + i]! }
        let levelParams := (List.range a.levelParams.length).map levelName
        addDecl <| .inductDecl levelParams a.numParams
          [{ name := d.name, type := terms[at_]!, ctors }] false
      else addDecl <| d.declaration terms[at_]! terms[at_ + 1]!
      continue
    let Sum.inl n := d | continue
    let name := rename[n]!
    let c := store[n]!
    let levelParams := (List.range c.levelParams.length).map levelName
    let type := terms[at_]!
    let value := terms[at_ + 1]!
    match c with
    | .thmInfo a =>
      addDecl <| .thmDecl { a with name, levelParams, type, value, all := [name] }
    | .defnInfo a =>
      addDecl <| .defnDecl { a with name, levelParams, type, value, all := [name] }
    | .opaqueInfo a =>
      addDecl <| .opaqueDecl { a with name, levelParams, type, value, all := [name] }
    | .inductInfo a =>
      unless a.all == [n] && a.numNested == 0 do throwError "unsupported inductive block {n}"
      let ctors := a.ctors.zipIdx.map fun (k, i) =>
        { name := rename.getD k (dest ++ k), type := terms[at_ + 1 + i]! }
      addDecl <| .inductDecl levelParams a.numParams [{ name, type, ctors }] false
    | _ => pure ()
  logInfo m!"{left.size} declarations"

open Lean.Elab.Command in
/-- State a proof again in its final form. -/
elab "replay_proof " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  let text := (String.join [part1, part2, part3, part4, part5, part6]).toUTF8
  let text := ByteArray.mk (text.data.filter (· != 10))
  liftCoreM <| replay f n text table header

end ShortFLT.Replay
