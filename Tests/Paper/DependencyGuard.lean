import Lean

/-! Dependency audit of the two conditional results. Both use the same policy.
The audit takes a declaration name after elaboration. It imports neither the
candidate proofs nor any stored certificates. -/

namespace PaperDependency

open Lean Elab Command

private def excluded : Array Name := #[
  -- Packet acceptance and its projections
  `GlobalCheck.payment,
  `GlobalCheck.contour,
  `GlobalCheck.graph,
  `GlobalCheck.assembly,
  `GlobalCheck.common,
  `GlobalCheck.sharedBias,
  `GlobalCheck.positive,
  `GlobalCheck.exactPrice,
  `GlobalCheck.pricesOK,
  `GlobalCheck.price_eq,
  `GlobalCheck.tests,
  `GlobalCheck.keys,
  `GlobalCheck.starts,
  `GlobalCheck.spans,
  `GlobalCheck.assembled,
  `GlobalCheck.input,
  `GlobalCheck.finite,
  `GlobalCheck.radius,
  `GlobalCheck.room,
  `GlobalCheck.counts,
  `GlobalCheck.growth,
  `GlobalCheck.bound,
  -- Receipt routes and fixed upper endpoints
  `Sharded.implies,
  `Sharded.assemble,
  `Sharded.globalOfReceipts,
  `Sharded.endpoint,
  `Sharded.fromReceipts,
  `Joint.Bundle.accept,
  `Joint.Bundle.globalCheck,
  `Joint.endpoint,
  `SitePacket.endpoint,
  `GlobalClient.endpoint,
  `BasisPacket.endpoint,
  `Unified.accepted,
  `Unified.upper,
  `Unified.rowEndpoint,
  `Unified.endpoint,
  `Gauge.join,
  `Gauge.endpoint,
  `GaugeMask.endpoint,
  `PacketJoin.evidence,
  `PacketJoin.bound,
  `PacketJoin.real_evidence,
  `PacketJoin.real_bound,
  `Base.goal_endpoint,
  `Assembly.conditional,
  `Coefficient.conditional,
  `PaymentClient.conditional,
  `CoverageClient.conditional,
  `WalkClient.conditional,
  `Walk.target,
  `Growth1324.limit_le_of_packet,
  `Growth1324.limit_lt_of_packet,
  `Growth1324.limit_le_of_receipts,
  `Growth1324.limit_lt_of_receipts,
  -- Checked upper tables
  `Growth1324.Upper.Data.RowWindows.Facts.upto384,
  `RealTables.rows_from_windows,
  `PriceKey.common_supplied,
  `PacketColumns.columns_ok,
  `RealTables.code_runs,
  `RealTables.ranges,
  `RealTables.cells,
  `RealTables.walks,
  `RealTables.walk_fields,
  `RealTables.extra_of_walks,
  `RealTables.open_of_windows,
  `RealTables.checks,
  `RealTables.bound_of_open,
  `RealTables.bound_of_windows,
  `RealTables.bound_applied,
  -- Accepted lower records and their consumers
  `Domino.Motif.Bind.LowerTop.lowerTop,
  `Domino.Motif.Bind.LowerTop.lowerTop_of_columns,
  `Domino.Motif.Bind.LowerTop.bound_of_inputs,
  `Domino.Motif.Bind.LowerTop.tests_of_places,
  `Domino.Motif.Bind.Assembly.finite80_of_parts,
  `Domino.Motif.Bind.Assembly.finite80_of_records,
  `Domino.Motif.Bind.Rule.Real.finiteRecord,
  `Domino.Motif.Bind.Finite80.rangeX,
  `Domino.Motif.Bind.Finite80.sites,
  `Domino.Motif.Bind.Finite80.mass,
  `Domino.Motif.Bind.Finite80.small,
  `Domino.Motif.Bind.Finite80.bound_of_heavy,
  `Domino.Motif.Bind.Finite80.bound_of_slope,
  `Domino.Motif.Bind.siteOf,
  `Domino.Motif.Bind.allSites,
  `Domino.Motif.Bind.slope_client,
  `Domino.Motif.Bind.ticks_client,
  `Domino.Motif.Bind.site_client,
  -- Stored lower tests
  `Domino.Motif.TreeChart.chart_region,
  `Domino.Motif.TreeChart.paid_rows,
  `Domino.Motif.TreeChart.paid_rows_closed,
  `Domino.Motif.Bind.KeepStore.supply,
  `Domino.Motif.Bind.SourceLink.inside,
  `Domino.Motif.Bind.SourceMarks.Certificate.inside,
  `Domino.Motif.Bind.SourceMarks.Shared.inside,
  `Domino.Motif.Bind.SourceMarks.Full.inside,
  `Domino.Motif.Bind.SourceMarks.Full.blocks,
  `Domino.Motif.Bind.SourceMarks.Full.settled,
  `Domino.Motif.Bind.SourceMarks.Full.pay,
  `Domino.Motif.Bind.Rule.Lanes.Data.record_start,
  `Domino.Motif.Bind.Rule.Lanes.Data.record_floors,
  `Domino.Motif.Bind.Rule.Lanes.Data.record_parts,
  `Domino.Motif.Bind.Rule.Lanes.Data.site_tests,
  `Domino.Motif.Bind.Rule.Lanes.Data.tests_of_supply,
  -- Numerical lower endpoints and combined results
  `lower_end,
  `lower_end_of,
  `Domino.Motif.Bind.slope_rising,
  `Domino.Motif.Bind.eleven_of_seen,
  `Domino.Motif.Bind.strict_of_seen,
  `Domino.Motif.Join.oneLaw,
  `Domino.Motif.Join.oneLaw_strict,
  `Domino.Motif.Join.StrictCore.bound,
  `Domino.Motif.Join.StrictCore.gt,
  `Domino.Motif.Join.SiteHalf.closed,
  `Domino.Motif.Join.SiteHalf.strict,
  `Domino.Motif.Join.strictLaw,
  `Av1324.SplitLaw.target_le,
  `Av1324.SplitLaw.eleven_lt,
  `Growth1324.growth_rate_ends,
  `Growth1324.growth_rate_1324,
  -- Reserved future result names
  `PaperUpper.proposition13,
  `PaperUpper.proposition_13,
  `PaperUpper.prop13,
  `PaperUpper.storedData,
  `PaperUpper.storedConditions,
  `PaperUpper.data_conditions,
  `PaperLower.storedData,
  `PaperLower.storedConditions,
  `PaperLower.data_conditions,
  `PaperLower.lowerData,
  `PaperLower.lower_data]

private def inDataOnly : Array Name := #[
  `Domino.Motif.Bind.Rule.Real.common_law,
  `Domino.Motif.Bind.Rule.Real.rate_ranges,
  `Domino.Motif.Bind.Rule.Real.whole,
  `Domino.Motif.Bind.Rule.Real.listed,
  `Domino.Motif.Bind.Ticks.real_factors,
  `Domino.Motif.Bind.Ticks.Full.seed_facts,
  `Domino.Motif.Bind.Ticks.Full.live,
  `Domino.Motif.Bind.Ticks.Full.table_law]

private def dataDefinitions : Array Name := #[
  `Domino.Motif.Bind.LowerTop.packet,
  `Domino.Motif.Bind.LowerTop.prices,
  `Domino.Motif.Bind.LowerTop.assignment,
  `Domino.Motif.Bind.Ticks.Full.sheet]

private def supplied : Array Name := #[
  `PaperUpper.U1,
  `PaperUpper.U2,
  `PaperUpper.U3,
  `PaperLower.L1,
  `PaperLower.L2,
  `PaperLower.L3,
  `Gauge.Evidence,
  `GaugeMask.Evidence,
  `Unified.Receipts,
  `Joint.Bundle,
  `PacketJoin.Checks,
  `RealTables.Open,
  `Domino.Motif.Bind.LowerTop.PaidRows,
  `Domino.Motif.Bind.LowerTop.SiteTests,
  `Domino.Motif.Bind.LowerTop.RunSupply,
  `Domino.Motif.Bind.Finite80]

private def acceptance : Array Name := #[
  `GlobalCheck.accept,
  `Sharded.accept]

private def excludedSet : NameHashSet := Id.run do
  let mut names : NameHashSet := {}
  for n in excluded do
    names := names.insert n
  return names

private def acceptedCheck (lhs rhs : Expr) : Option Name := do
  guard (rhs.isConstOf ``Bool.true)
  let .const n _ := lhs.getAppFn | none
  guard (acceptance.contains n)
  return n

/-- Inspect a declaration's result as written. Do not enter a function's
binders. A conditional implication and a closed conjunction are different
interfaces. Follow nullary aliases without reducing any table by computation. -/
private def suppliedResult (env : Environment) (ty : Expr) : Option Name := Id.run do
  let mut todo := #[ty]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    match e with
    | .mdata _ body => todo := todo.push body
    | .letE _ _ value body _ => todo := todo.push (body.instantiate1 value)
    | .forallE .. => continue
    | _ =>
      let .const n _ := e.getAppFn | continue
      if supplied.contains n then return some n
      if e.isAppOfArity ``And 2 then
        todo := (todo.push e.appArg!).push e.appFn!.appArg!
      else if e.isAppOfArity ``Eq 3 then
        let a := e.appFn!.appArg!
        let b := e.appArg!
        if let some k := acceptedCheck a b <|> acceptedCheck b a then
          return some k
      else if e.isConst && !seen.contains n then
        seen := seen.insert n
        if let some (.defnInfo v) := env.find? n then
          todo := todo.push v.value
  return none

/-- Check a prospective closed result without introducing a declaration. -/
def checkResult (ty : Expr) : CommandElabM Unit := do
  if let some n := suppliedResult (← getEnv) ty then
    throwError "paper proof supplies {n.toString}"

/-- Both signatures and values count. In particular an opaque constant is
not a leaf. Follow inductive families, constructor types and recursor rules. -/
private def references (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ match c with
    | .thmInfo v => v.value.getUsedConstants
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | .recInfo v => (v.rules.map (·.rhs.getUsedConstants)).toArray.flatten
    | _ => #[]

private def reject (n : Name) : CommandElabM Unit :=
  throwError "paper proof reaches {n.toString}"

/-- Visit each name independently on an ordinary path and on a path
through a pinned proof-carrying data definition. Only the embedded
witness list changes status on the latter path. No subtree is trusted. -/
private def walk (env : Environment) (roots : Array Name) : CommandElabM Unit := do
  let mut todo := roots.map fun n => (n, false)
  let mut ordinary : NameHashSet := {}
  let mut embedded : NameHashSet := {}
  while !todo.isEmpty do
    let (n, inside) := todo.back!
    todo := todo.pop
    if inside then
      if embedded.contains n then continue
      embedded := embedded.insert n
    else
      if ordinary.contains n then continue
      ordinary := ordinary.insert n
    let some c := env.find? n | throwError "unresolved paper dependency {n.toString}"
    if excludedSet.contains n || (!inside && inDataOnly.contains n) then
      reject n
    if let some k := suppliedResult env c.type then
      throwError "paper proof supplies {k.toString}"
    let refs := references c
    -- Prefer a directly cited shortcut to one further down a different path.
    -- Resolve simultaneous hits by policy order, independent of hash order.
    if refs.any (fun k => excludedSet.contains k) then
      for k in excluded do
        if refs.contains k then reject k
    let next := inside || dataDefinitions.contains n
    for k in refs do
      todo := todo.push (k, next)

/-- Audit a collection of controls with one visited set per path kind. -/
def checkAll (roots : Array Name) : CommandElabM Unit := do
  if roots.isEmpty then throwError "empty paper dependency audit"
  walk (← getEnv) roots

/-- Run on one named candidate, including its own type and proof. -/
def check (candidate : Name) : CommandElabM Unit :=
  checkAll #[candidate]

end PaperDependency
