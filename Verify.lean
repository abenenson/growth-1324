module

public import Growth1324
public meta import Lean.Elab.Command
public meta import Lean.Meta.LetToHave

public section

/-! # What the two final theorems say and what they depend on

`strong_growth_rate_1324` is the main theorem, with `100000000/8803089 < L < 1197/100`. `growth_rate_1324` is its consequence, with
`11 < L < 12`.

This file fails to compile if one of these checks fails.

| Check | Contents |
| --- | --- |
| 1 | `StrongGrowthRate1324` and `GrowthRate1324` written out, the series with `a` |
| 2 | the two theorems prove these statements and have no hypothesis. The steps from two bounds have exactly two hypotheses |
| 3 | these four theorems use only the three standard axioms |
| 4 | `import Growth1324` loads exactly the modules that `data/modules.tsv` lists |
| 5 | how the next checks find everything that a declaration depends on |
| 6 | the two theorems have exactly these types and depend on the three standard axioms, and on nothing hidden or unsafe |
| 7 | every declaration in these modules uses only these axioms. Unsafe and partial ones are only where they may be |
| 8 | the compiled files of the four overviews declare nothing |

Checks 5 to 8 first run on planted faults and have to report each of them. -/

open Filter Topology

set_option Elab.async false

/-! ## 1. The statements, with the definitions of `a` and `Avoids` written out in the limit -/

example : Growth1324.StrongGrowthRate1324 ↔ ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (Nat.card {π : Equiv.Perm (Fin n) //
      ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ π i < π k ∧ π k < π j ∧ π j < π l} : ℝ) ^
        (1 / (n : ℝ))) atTop (𝓝 L) ∧
    (100000000 : ℝ) / 8803089 < L ∧ L < 1197 / 100 ∧
    (∀ t : ℝ, 0 < t → t < 1 / L → Summable fun n : ℕ ↦ (Growth1324.a n : ℝ) * t ^ n) ∧
    (∀ t : ℝ, 1 / L < t → ¬ Summable fun n : ℕ ↦ (Growth1324.a n : ℝ) * t ^ n) := Iff.rfl

example : Growth1324.GrowthRate1324 ↔ ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (Nat.card {π : Equiv.Perm (Fin n) //
      ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ π i < π k ∧ π k < π j ∧ π j < π l} : ℝ) ^
        (1 / (n : ℝ))) atTop (𝓝 L) ∧
    11 < L ∧ L < 12 ∧
    (∀ t : ℝ, 0 < t → t < 1 / L → Summable fun n : ℕ ↦ (Growth1324.a n : ℝ) * t ^ n) ∧
    (∀ t : ℝ, 1 / L < t → ¬ Summable fun n : ℕ ↦ (Growth1324.a n : ℝ) * t ^ n) := Iff.rfl

/-! ## 2. The two theorems, without a hypothesis, and the steps from two bounds with their two -/

example : ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (Nat.card {π : Equiv.Perm (Fin n) //
      ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ π i < π k ∧ π k < π j ∧ π j < π l} : ℝ) ^
        (1 / (n : ℝ))) atTop (𝓝 L) ∧
    (100000000 : ℝ) / 8803089 < L ∧ L < 1197 / 100 ∧
    (∀ t : ℝ, 0 < t → t < 1 / L → Summable fun n : ℕ ↦ (Growth1324.a n : ℝ) * t ^ n) ∧
    (∀ t : ℝ, 1 / L < t → ¬ Summable fun n : ℕ ↦ (Growth1324.a n : ℝ) * t ^ n) :=
  Growth1324.strong_growth_rate_1324

example : ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (Nat.card {π : Equiv.Perm (Fin n) //
      ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ π i < π k ∧ π k < π j ∧ π j < π l} : ℝ) ^
        (1 / (n : ℝ))) atTop (𝓝 L) ∧
    11 < L ∧ L < 12 ∧
    (∀ t : ℝ, 0 < t → t < 1 / L → Summable fun n : ℕ ↦ (Growth1324.a n : ℝ) * t ^ n) ∧
    (∀ t : ℝ, 1 / L < t → ¬ Summable fun n : ℕ ↦ (Growth1324.a n : ℝ) * t ^ n) :=
  Growth1324.growth_rate_1324

example
    (lower : ∀ L : ℝ,
      Tendsto (fun n : ℕ ↦ (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) → 11 < L)
    (upper : ∀ L : ℝ,
      Tendsto (fun n : ℕ ↦ (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) → L < 12) :
    Growth1324.GrowthRate1324 :=
  Growth1324.growth_rate_1324_of_bounds lower upper

example (lower : (100000000 : ℝ) / 8803089 < Growth1324.Forest.Strip.L) (upper : Growth1324.Forest.Strip.L < 1197 / 100) :
    Growth1324.StrongGrowthRate1324 :=
  Growth1324.strong_growth_rate_1324_of_bounds lower upper

/-! ## 3. The axioms -/

/-- info: 'Growth1324.strong_growth_rate_1324' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Growth1324.strong_growth_rate_1324

/-- info: 'Growth1324.growth_rate_1324' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Growth1324.growth_rate_1324

/-- info: 'Growth1324.strong_growth_rate_1324_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Growth1324.strong_growth_rate_1324_of_bounds

/-- info: 'Growth1324.growth_rate_1324_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Growth1324.growth_rate_1324_of_bounds

/-! ## 4. The modules

A module that the list names and that is not loaded is an error, and so is a loaded module of the library that the
list does not name. -/

open Lean Elab Command

public meta section

namespace Verify

/-- The module names in `data/modules.tsv`. -/
def listed : List String :=
  (((include_str "data" / "modules.tsv").splitOn "\n").drop 1).filterMap fun line ↦
    match line.splitOn "\t" with
    | name :: _ => if name.isEmpty then none else some name
    | [] => none

run_cmd do
  let loaded : List String := ((← getEnv).header.moduleNames.toList.map fun m ↦ m.toString).filter fun m ↦
    m == "Growth1324" || m.startsWith "Growth1324."
  let inList := Std.HashSet.ofList listed
  let inUse := Std.HashSet.ofList loaded
  let absent := listed.filter fun m ↦ !inUse.contains m
  let extra := loaded.filter fun m ↦ !inList.contains m
  unless listed.length == inList.size && !listed.isEmpty do
    throwError "data/modules.tsv is empty or names a module twice"
  unless absent.isEmpty && extra.isEmpty do
    throwError "listed and not loaded: {absent}\nloaded and not listed: {extra}"

/-! ## 5. What a declaration depends on

`#print axioms` looks up a stored list for each imported declaration. The checks below do not use these lists. They
start from declarations of the listed modules and read every type, value and proof that these use, also those in
Mathlib and in Lean. For the two walks we load the library again with its private declarations and proofs.

**Unsafe and partial declarations.** Lean's kernel refuses a safe declaration that uses one, so no theorem can depend
on them. The checks do not rely on that: a walk that meets one reports it. -/

/-- Every name that a declaration uses in its type, its value or proof, its constructors and its reduction rules. -/
def uses (info : ConstantInfo) : Array Name :=
  let value := (info.value? (allowOpaque := true)).toArray
  let rules := match info with
    | .recInfo v => v.rules.toArray.map fun rule ↦ rule.rhs
    | _ => #[]
  let constructors := match info with
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  (#[info.type] ++ value ++ rules).flatMap Expr.getUsedConstants ++ constructors

/-- Is the declaration unsafe or partial? -/
def isLoose (info : ConstantInfo) : Bool := info.isUnsafe || info.isPartial

/-- What a walk through declarations has found. -/
structure Found where
  /-- Each name that was reached, with a declaration that uses it. A declaration at the start stands beside itself. -/
  usedBy : Std.HashMap Name Name
  /-- The axioms among these names. -/
  axioms : Array Name
  /-- The opaque constants among them. Lean keeps the value of such a constant to itself. -/
  opaques : Array Name
  /-- The unsafe and the partial declarations among them. The walk does not go on from these. -/
  notSafe : Array Name
  /-- The names that belong to no declaration. -/
  missing : Array Name

/-- Follows the declarations in `start` through everything that they use, and visits each name once. -/
def follow (env : Environment) (start : Array ConstantInfo) : Found := Id.run do
  let mut usedBy : Std.HashMap Name Name := {}
  let mut axioms : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut notSafe : Array Name := #[]
  let mut missing : Array Name := #[]
  let mut todo := start
  for info in start do
    usedBy := usedBy.insert info.name info.name
  repeat
    let some info := todo.back? | break
    todo := todo.pop
    match info with
    | .axiomInfo _ => axioms := axioms.push info.name
    | .opaqueInfo _ => opaques := opaques.push info.name
    | _ => pure ()
    for name in uses info do
      unless usedBy.contains name do
        usedBy := usedBy.insert name info.name
        match env.find? name with
        | none => missing := missing.push name
        | some next =>
          if isLoose next then
            notSafe := notSafe.push name
          else
            todo := todo.push next
  return { usedBy, axioms, opaques, notSafe, missing }

/-- The uses that lead from a declaration at the start to `name`. -/
def Found.chain (found : Found) (name : Name) : String := Id.run do
  let mut last := name
  let mut names := [name.toString]
  repeat
    let some user := found.usedBy[last]? | break
    if user == last then break
    last := user
    names := user.toString :: names
  return " uses ".intercalate names

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- One line for each axiom that is not standard, each unsafe or partial declaration and each missing one. -/
def Found.wrong (found : Found) : List String :=
  let others := found.axioms.toList.filter fun a ↦ !standard.contains a
  (others.map fun a ↦ s!"axiom {a}: {found.chain a}") ++
    (found.notSafe.toList.map fun a ↦ s!"unsafe or partial declaration {a}: {found.chain a}") ++
    found.missing.toList.map fun a ↦ s!"no declaration {a}: {found.chain a}"

/-! The next four declarations are for the controls. A check has to report each planted fault, or it proves nothing. -/

/-- Lean makes a copy of this recursive definition for its compiler. -/
def steps : Nat → Nat
  | 0 => 0
  | n + 1 => steps n + 1

/-- Written with `partial`. Lean stores this as an opaque constant beside a partial copy. -/
partial def loops (n : Nat) : Nat := loops (n + 1)

/-- Lean adds the function `Side.ctorIdx`, which numbers the constructors, and a copy of it for its compiler. -/
inductive Side where
  | left
  | right

/-- A type with one constructor gets no such copy. -/
structure Single where
  value : Nat

/-- The name of the copy that Lean makes of the recursive definition `name`. -/
def copyOf (name : Name) : Name := .str name "_unsafe_rec"

/-- The name of the copy that Lean makes of `T.ctorIdx`. -/
def indexCopyOf (type : Name) : Name := .str (.str type "ctorIdx") "_impl"

/-- A theorem with a false proof that uses `values`. It is never added to Lean. -/
def control (type : Expr) (values : List Name) (levels : List Name := []) : ConstantInfo :=
  .thmInfo { name := `control, levelParams := levels, type := type,
             value := mkAppN (mkConst ``True.intro) (values.toArray.map fun a ↦ mkConst a) }

run_cmd do
  let env ← getEnv
  let cases : List (Name × String) :=
    [(``sorryAx, "axiom"), (``unsafeCast, "unsafe or partial declaration"),
     (copyOf ``loops, "unsafe or partial declaration"), (copyOf ``steps, "unsafe or partial declaration"),
     (`nothing, "no declaration")]
  for (name, kind) in cases do
    let wrong := (follow env #[control (mkConst ``False) [name]]).wrong
    unless wrong == [s!"{kind} {name}: control uses {name}"] do
      throwError "the walk does not report {name} as it should: {wrong}"

/-! ## 6. The two theorems

This check starts from `strong_growth_rate_1324` alone, and then from `growth_rate_1324` alone. -/

/-- Does the constant belong to this library or to this file? -/
def isOurs (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Growth1324
  | none => true

/-- What is wrong with a proof of a final theorem, and the opaque constants of Lean and Mathlib that it depends on.

Its type has to be the constant `statement`, without a universe parameter. It has to depend on exactly the three
standard axioms and on nothing unsafe or partial. A function that calls itself and is written with `partial` is an
opaque constant that has a copy. The proof must not use one, wherever it comes from, and no other opaque constant of
this library. -/
def wrongMain (env : Environment) (statement : Name) (proof : ConstantInfo) : List String × List Name :=
  let found := follow env #[proof]
  let unused := standard.filter fun a ↦ !found.axioms.contains a
  let (written, others) := found.opaques.toList.partition fun a ↦ (env.find? (copyOf a)).isSome
  let (ours, foreign) := others.partition fun a ↦ isOurs env a
  let wrong := (if proof.type == mkConst statement then [] else [s!"the type is not {statement}"]) ++
    (if proof.levelParams.isEmpty then [] else ["there is a universe parameter"]) ++
    (unused.map fun a ↦ s!"{a} is not used, so the proof was not read") ++ found.wrong ++
    (written.map fun a ↦ s!"function written with partial {a}: {found.chain a}") ++
    ours.map fun a ↦ s!"opaque constant {a}: {found.chain a}"
  (wrong, foreign)

/-- An opaque constant for a control. -/
opaque unseen : Nat

/-- The controls use the same full imports as the real checks. Add the local opaque
constant to a separate copy for the controls alone. -/
def checkMainControls (library : Environment) : CommandElabM Unit := do
  let some (.opaqueInfo localDecl) := (← getEnv).find? ``unseen
    | throwError "missing opaque control"
  let .ok env := library.addDeclCore 0 0 (.opaqueDecl localDecl) none
    | throwError "the kernel rejected the opaque control"
  let wanted := ``Growth1324.StrongGrowthRate1324
  let statement := mkConst wanted
  let reader := `Growth1324.Lower.ForestTable.Reader.number
  let ofLean := ``Nat.toSuperDigitsAux
  let unread := standard.map fun a ↦ s!"{a} is not used, so the proof was not read"
  let cases : List (String × ConstantInfo × List String) :=
    [("the right form", control statement standard, []),
     ("one more hypothesis", control (.forallE `h (mkConst ``True) statement .default) standard,
       [s!"the type is not {wanted}"]),
     ("a universe parameter", control statement standard [`u], ["there is a universe parameter"]),
     ("the weaker statement", control (mkConst ``Growth1324.GrowthRate1324) standard, [s!"the type is not {wanted}"]),
     ("another statement and no axiom", control (mkConst ``True) [], s!"the type is not {wanted}" :: unread),
     ("an opaque constant", control statement [``unseen], [s!"opaque constant {``unseen}: control uses {``unseen}"]),
     ("a function written with partial", control statement [reader],
       [s!"function written with partial {reader}: control uses {reader}"]),
     ("such a function of Lean itself", control statement [ofLean],
       [s!"function written with partial {ofLean}: control uses {ofLean}"])]
  for (what, proof, expected) in cases do
    let (wrong, _) := wrongMain env wanted proof
    unless wrong == expected do
      throwError "the check of the final theorems is wrong about {what}: {wrong}"

/-- Walk the actual proof bodies in the full library. -/
def checkMain (env : Environment) : CommandElabM Unit := do
  let wanted := ``Growth1324.StrongGrowthRate1324
  for (name, type) in [(``Growth1324.strong_growth_rate_1324, wanted), (``Growth1324.growth_rate_1324, ``Growth1324.GrowthRate1324)] do
    let some main := env.find? name | throwError "there is no theorem {name}"
    let (wrong, foreign) := wrongMain env type main
    unless wrong.isEmpty do
      throwError String.intercalate "\n" wrong
    logInfo s!"{name} has the type {type} and uses exactly {standard}. \
      It depends on {foreign.length} opaque constants of Lean and Mathlib: {foreign}"

/-! ## 7. Every declaration

This check covers all declarations of the listed modules, whether the two theorems use them or not. It starts from
the safe ones.

**Where unsafe and partial declarations may be.** Lean itself makes two kinds of copies for its compiler: one of each
recursive definition, and one of the function that numbers the constructors of a data type. A copy is accepted in this
exact form only. Every other unsafe or partial declaration has to be in a module of `commandModules`. -/

/-- The modules that contain a function written with `partial`. They define commands, and the kernel checks each term
that such a command returns. A module that needs no entry must not be here. Every unsafe or partial declaration in them
that is no copy is printed, so that a reader can compare it with the source. -/
def commandModules : List Name :=
  [`Growth1324.Lower.ForestTable.Reader]

/-- Do a copy and its original stand in the same module, with the same universe parameters and the same type? Lean
writes some `let` in the type of the original as `have`. So types that differ are compared once more after this change
on both sides. -/
def fits (env : Environment) (copy original : DefinitionVal) : MetaM Bool := do
  unless env.getModuleIdxFor? copy.name == env.getModuleIdxFor? original.name do
    return false
  unless copy.levelParams == original.levelParams do
    return false
  if copy.type == original.type then
    return true
  let one ← Lean.Meta.letToHave copy.type
  let other ← Lean.Meta.letToHave original.type
  return one == other

/-- Is this the partial copy `f._unsafe_rec` of a safe definition `f`? If `f` was written with `partial`, then it is an
opaque constant and no definition, so the answer is no. -/
def isRecursiveCopy (env : Environment) (copy : DefinitionVal) : MetaM Bool := do
  let .str name "_unsafe_rec" := copy.name | return false
  let some (.defnInfo original) := env.find? name | return false
  unless (ConstantInfo.defnInfo copy).isPartial && original.safety == .safe do
    return false
  fits env copy original

/-- Is this the unsafe copy `T.ctorIdx._impl` of the safe definition `T.ctorIdx`, for a safe data type `T` that does not
have exactly one constructor? Its value may use only the names in its type and `getObjTagNat`. -/
def isIndexCopy (env : Environment) (copy : DefinitionVal) : MetaM Bool := do
  let .str index "_impl" := copy.name | return false
  let .str type "ctorIdx" := index | return false
  let some (.inductInfo data) := env.find? type | return false
  let some (.defnInfo original) := env.find? index | return false
  let allowed := copy.type.getUsedConstants.push ``getObjTagNat
  unless (ConstantInfo.defnInfo copy).isUnsafe && original.safety == .safe && !data.isUnsafe do
    return false
  unless data.ctors.length != 1 && env.getModuleIdxFor? type == env.getModuleIdxFor? index do
    return false
  unless copy.value.getUsedConstants.all fun name ↦ allowed.contains name do
    return false
  fits env copy original

/-- Is this a copy that Lean has made for its compiler? -/
def isCopy (env : Environment) (info : ConstantInfo) : MetaM Bool := do
  let .defnInfo copy := info | return false
  if ← isRecursiveCopy env copy then
    return true
  isIndexCopy env copy

/-- The kind of an unsafe or partial declaration, for a reader. -/
def kindOf (info : ConstantInfo) : String :=
  let safety := if info.isUnsafe then "unsafe" else "partial"
  match info with
  | .defnInfo _ => s!"{safety} definition"
  | .opaqueInfo _ => s!"{safety} opaque constant"
  | .thmInfo _ => s!"{safety} theorem"
  | .axiomInfo _ => s!"{safety} axiom"
  | .inductInfo _ => s!"{safety} inductive type"
  | .ctorInfo _ => s!"{safety} constructor"
  | .recInfo _ => s!"{safety} recursor"
  | .quotInfo _ => s!"{safety} quotient"

/-- What the check has found about the unsafe and partial declarations of some modules. -/
structure Loose where
  /-- What is wrong. -/
  wrong : List String
  /-- The declarations in listed modules that are no copies, each with its module and its kind. -/
  accepted : List String
  /-- How many copies each module has. -/
  copies : Std.HashMap Name Nat

/-- Sorts the unsafe and partial declarations in `all`. In the modules `byHand` those that are no copies are accepted
and named, and each of these modules needs at least one of them. -/
def looseReport (env : Environment) (byHand : List Name) (all : Array (Name × ConstantInfo)) : MetaM Loose := do
  let mut wrong : List String := []
  let mut accepted : List String := []
  let mut needed : List Name := []
  let mut copies : Std.HashMap Name Nat := {}
  for (place, info) in all do
    if isLoose info then
      if ← isCopy env info then
        copies := copies.insert place (copies.getD place 0 + 1)
      else if byHand.contains place then
        needed := place :: needed
        accepted := s!"{info.name} in {place}: {kindOf info}" :: accepted
      else
        wrong := s!"{info.name} in {place} is unsafe or partial" :: wrong
  for place in byHand do
    unless needed.contains place do
      wrong := s!"{place} needs no entry in the list" :: wrong
  return { wrong := wrong.reverse, accepted := accepted.reverse, copies }

/-- The definition with this name. -/
def definition (env : Environment) (name : Name) : CommandElabM DefinitionVal := do
  let some (.defnInfo found) := env.find? name | throwError "{name} is not a definition"
  return found

/- Copies as Lean makes them, and the same copies with one fault each. -/
run_cmd do
  let env ← getEnv
  let copy ← definition env (copyOf ``steps)
  let ofPartial ← definition env (copyOf ``loops)
  let index ← definition env (indexCopyOf ``Side)
  let single ← definition env (.str ``Single "ctorIdx")
  let tag := mkConst ``getObjTagNat [Lean.Level.one]
  let cases : List (String × DefinitionVal × Bool) :=
    [("the copy of a recursive definition", copy, true),
     ("a copy that is unsafe and not partial", { copy with safety := index.safety }, false),
     ("a copy that is safe", { copy with safety := .safe }, false),
     ("a copy with another type", { copy with type := mkConst ``Nat }, false),
     ("a copy with a universe parameter", { copy with levelParams := [`u] }, false),
     ("a copy without an original", { copy with name := copyOf `nothing }, false),
     ("a copy of a definition in another module", { copy with name := copyOf ``Nat.nextPowerOfTwo }, false),
     ("the copy of a function written with partial", ofPartial, false),
     ("the copy of a constructor number", index, true),
     ("a constructor number with a shorter value", { index with value := tag }, true),
     ("a constructor number with another value", { index with value := mkConst ``unsafeCast }, false),
     ("a constructor number that is partial", { index with safety := copy.safety }, false),
     ("a constructor number for one constructor",
       { single with name := indexCopyOf ``Single, safety := index.safety, value := tag }, false)]
  for (what, info, expected) in cases do
    let answer ← liftTermElabM (isCopy env (.defnInfo info))
    unless answer == expected do
      throwError "the check of copies is wrong about {what}"
  -- Two types that differ only in `let` and `have`, and two that also have another value there.
  let original ← definition env ``steps
  let typeWith (value : Expr) (isHave : Bool) : Expr :=
    .forallE `n (mkConst ``Nat) (.letE `m (mkConst ``Nat) value (mkApp (mkConst ``Fin) (.bvar 0)) isHave) .default
  for (value, expected) in [(Expr.bvar 0, true), (mkNatLit 2, false)] do
    let one := { copy with type := typeWith value false }
    let other := { original with type := typeWith (.bvar 0) true }
    unless (← liftTermElabM (fits env one other)) == expected do
      throwError "the comparison of types with let and have is wrong for {one.type} and {other.type}"
  -- The same with whole modules. The module is `place`. The last two columns are what is wrong and what is accepted.
  let place := `Growth1324.Statement
  let whole : List (String × List Name × List DefinitionVal × List String × List String) :=
    [("two copies", [], [copy, index], [], []),
     ("a function written with partial", [], [copy, ofPartial],
       [s!"{ofPartial.name} in {place} is unsafe or partial"], []),
     ("an unsafe declaration beside a safe one", [], [{ copy with safety := index.safety }],
       [s!"{copy.name} in {place} is unsafe or partial"], []),
     ("a listed module", [place], [copy, ofPartial], [], [s!"{ofPartial.name} in {place}: partial definition"]),
     ("a damaged copy in a listed module", [place], [index, { copy with type := mkConst ``Nat }], [],
       [s!"{copy.name} in {place}: partial definition"]),
     ("an unsafe declaration in a listed module", [place], [{ copy with safety := index.safety }], [],
       [s!"{copy.name} in {place}: unsafe definition"]),
     ("a listed module that has only copies", [place], [copy, index], [s!"{place} needs no entry in the list"], [])]
  for (what, byHand, infos, wrong, accepted) in whole do
    let all := infos.toArray.map fun info ↦ (place, ConstantInfo.defnInfo info)
    let found ← liftTermElabM (looseReport env byHand all)
    unless found.wrong == wrong && found.accepted == accepted do
      throwError "the check of unsafe and partial declarations is wrong about {what}: {found.wrong}, {found.accepted}"

/-- A module with the theorem `term_eq`, which is private. So it stands only in the last part of the compiled file. -/
def privateModule : Name := `Growth1324.Shared.Radius

/-- Is this the name of a private declaration `term_eq`? -/
def isTermEq (name : Name) : Bool := isPrivateName name && name matches .str _ "term_eq"

/-- All declarations in the listed modules, each with its module. -/
def declarations (env : Environment) : Array (Name × ConstantInfo) := Id.run do
  let inList := Std.HashSet.ofList listed
  let mut all : Array (Name × ConstantInfo) := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if inList.contains name.toString then
      for info in data.constants do
        all := all.push (name, info)
  return all

run_cmd do
  let env ← importModules #[{ module := `Growth1324 }] {} (level := .private)
  checkMainControls env
  checkMain env
  let all := declarations env
  unless all.any fun (place, info) ↦ place == privateModule && isTermEq info.name do
    throwError "the private theorem term_eq of {privateModule} is not there. So Lean has not loaded the private parts \
      of the compiled files, and this check would not see what is declared in them"
  let loose ← liftTermElabM (looseReport env commandModules all)
  unless loose.wrong.isEmpty do
    throwError String.intercalate "\n" loose.wrong
  let start := (all.filter fun (_, info) ↦ !isLoose info).map fun (_, info) ↦ info
  let found := follow env start
  unless found.wrong.isEmpty do
    throwError String.intercalate "\n" found.wrong
  unless standard.all fun a ↦ found.axioms.contains a do
    throwError "only {found.axioms} was found, so the check has not read the proofs"
  -- scripts/check.sh reads the beginning of this line.
  logInfo s!"{start.size} declarations in {listed.length} modules, {found.usedBy.size} with all that they use. \
    Axioms: {found.axioms}. Unsafe or partial and left out: {all.size - start.size}"
  let rows := loose.copies.toArray.qsort fun a b ↦ a.1.toString < b.1.toString
  let number := rows.foldl (fun sum row ↦ sum + row.2) 0
  let lines := "\n".intercalate (rows.toList.map fun row ↦ s!"{row.2} in {row.1}")
  logInfo s!"{number} copies that Lean made for its compiler, in {rows.size} modules:\n{lines}"
  let named := "\n".intercalate loose.accepted
  logInfo s!"{loose.accepted.length} unsafe or partial declarations are no such copies. All are in the listed modules:\n\
    {named}"

/-! ## 8. The overviews

These modules only import others and must declare nothing. Here their compiled files are read again from the disk. A file
has three parts if the module uses the module system. A declaration that is not public stands only in the last one. -/

/-- The four overviews, and whether each uses the module system. -/
def overviews : List (Name × Bool) :=
  [(`Growth1324, true), (`Growth1324.Shared, true), (`Growth1324.Upper, true), (`Growth1324.Lower, true)]

/-- All parts of the compiled file of a module. If one is not there, this is an error. -/
def readParts (name : Name) (system : Bool) : IO (Array ModuleData) := do
  let file ← findOLean name
  let files := if system then
      #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
    else #[file]
  let parts ← readModuleDataParts files
  return parts.map fun part ↦ part.1

/-- What is wrong with the parts of an overview: another form than expected, or a constant. -/
def wrongParts (system : Bool) (parts : Array ModuleData) : List String := Id.run do
  let mut wrong : List String := []
  unless parts.size == (if system then 3 else 1) do
    wrong := s!"there are {parts.size} parts" :: wrong
  let mut number := 0
  for part in parts do
    number := number + 1
    unless part.isModule == system do
      wrong := s!"part {number} has the other form" :: wrong
    for name in part.constNames ++ part.constants.map (fun info ↦ info.name) ++ part.extraConstNames do
      wrong := s!"part {number} declares {name}" :: wrong
  return wrong.reverse

/- A fault that is planted in the last part alone, as a declaration that is not public would be. Then two modules that
do declare something, read from the disk. The private theorem of the second one is in the last part and not in the
first. -/
run_cmd do
  let planted := control (mkConst ``True) []
  let shared := (← readParts `Growth1324.Shared true).modify 2 fun part ↦ { part with constants := part.constants.push planted }
  unless wrongParts true shared == [s!"part 3 declares {planted.name}"] do
    throwError "the check of the overviews does not see a planted declaration: {wrongParts true shared}"
  let statement := wrongParts true (← readParts `Growth1324.Statement true)
  for number in [(1 : Nat), 2, 3] do
    unless statement.contains s!"part {number} declares {``Growth1324.GrowthRate1324}" do
      throwError "the check of the overviews does not see the declarations of Growth1324.Statement in part {number}"
  let parts := (← readParts privateModule true).map fun part ↦ part.constNames.any isTermEq
  unless parts[0]? == some false && parts[2]? == some true do
    throwError "the private theorem term_eq of {privateModule} has to be in part 3 and not in part 1: {parts}"

run_cmd do
  for (name, system) in overviews do
    let parts ← readParts name system
    let wrong := wrongParts system parts
    unless wrong.isEmpty do
      throwError "{name}: {wrong}"
    logInfo s!"{name}: 0 constants in the {parts.size} parts of its compiled file"

end Verify
