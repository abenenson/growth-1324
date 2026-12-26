import Growth1324.Upper.Check.SiteWalk.Cells.LaneRuns

/-! Coarse cells: all 92 lanes, 7360 cells. -/
namespace PacketFields

theorem coarse_lanes0_head : Word22.each (rowOK coarseRows 10 12 40 7) 23 = true := by
  decide +kernel
theorem coarse_lanes0_tail :
    Word22.each (fun l => rowOK coarseRows 10 12 40 7 (23+l)) 23 = true := by
  decide +kernel
theorem coarse_lanes0 : Word22.each (rowOK coarseRows 10 12 40 7) 46 = true :=
  join_runs (n := 23) (m := 23) coarse_lanes0_head coarse_lanes0_tail

theorem coarse_lanes1_head :
    Word22.each (fun l => rowOK coarseRows 10 12 40 7 (46+l)) 23 = true := by
  decide +kernel
theorem coarse_lanes1_tail :
    Word22.each (fun l => rowOK coarseRows 10 12 40 7 (46+(23+l))) 23 = true := by
  decide +kernel
theorem coarse_lanes1 : Word22.each (fun l => rowOK coarseRows 10 12 40 7 (46+l)) 46 = true :=
  join_runs (n := 23) (m := 23) coarse_lanes1_head coarse_lanes1_tail

end PacketFields
