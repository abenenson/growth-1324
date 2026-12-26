import Growth1324.Upper.Check.SiteWalk.Cells.LaneRuns

/-! Fine cells, lanes 29 to 57: 4640 cells. -/
namespace PacketFields

theorem fine_lanes1a_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (29+l)) 8 = true := by
  decide +kernel
theorem fine_lanes1a_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (29+(8+l))) 7 = true := by
  decide +kernel
theorem fine_lanes1a : Word22.each (fun l => rowOK fineRows 20 14 40 8 (29+l)) 15 = true :=
  join_runs (n := 8) (m := 7) fine_lanes1a_head fine_lanes1a_tail

theorem fine_lanes1b_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (44+l)) 7 = true := by
  decide +kernel
theorem fine_lanes1b_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (44+(7+l))) 7 = true := by
  decide +kernel
theorem fine_lanes1b : Word22.each (fun l => rowOK fineRows 20 14 40 8 (44+l)) 14 = true :=
  join_runs (n := 7) (m := 7) fine_lanes1b_head fine_lanes1b_tail

end PacketFields
