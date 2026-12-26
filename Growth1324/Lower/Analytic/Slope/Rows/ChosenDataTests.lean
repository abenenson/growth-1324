module

public import Growth1324.Lower.Data.Slope.Scales

/-! # The label-free checks of the chosen data at `j = 18`

One declaration for each conjunct, so that the kernel never holds more than one of
them. They cover every label with at most 18 vertices. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
noncomputable section

theorem ready_value : valueCheck rootC baseLow scaleData.root.1 scaleData.root.2 = true := by decide +kernel
theorem ready_jet : jetTest rootC (hull scaleData.root) 18 = true := by decide +kernel
theorem ready_root : rootTest (18+1) (rootJet 18 scaleData) = true := by decide +kernel
theorem ready_flat : scaleData.flat.check none = true := by decide +kernel
theorem ready_line : jetTest scaleData.flat.cell (hull scaleData.flat.mid) 18 = true := by decide +kernel
theorem ready_frame : frameOk scaleData.flat.cell (flatJet 18 scaleData) = true := by decide +kernel
theorem ready_zero : zeroTest (flatZero 18 scaleData) = true := by decide +kernel
theorem ready_deep : scaleData.deep.check (some 0) = true := by decide +kernel
theorem ready_con : frameOk (n := 1) scaleData.deep.cell (Det.con (hull scaleData.deep.mid)) = true := by
  decide +kernel
theorem ready_last : deepTest (deepZero 18 scaleData) = true := by decide +kernel

theorem ready18 : scaleData.check 18 = true := by
  simp only [Data.check,ready_value,ready_jet,ready_root,ready_flat,ready_line,ready_frame,ready_zero,ready_deep,
    ready_con,ready_last,Bool.and_self]

end
end Domino.Motif.Eight.Arith.Det
