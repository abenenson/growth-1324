import Growth1324.Upper.Check.SiteWalk.Cells.LaneRuns

/-! Fine cells, lanes 145 to 173: 4640 cells. -/
namespace PacketFields

theorem fine_lanes5a_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (145+l)) 8 = true := by
  decide +kernel
theorem fine_lanes5a_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (145+(8+l))) 7 = true := by
  decide +kernel
theorem fine_lanes5a : Word22.each (fun l => rowOK fineRows 20 14 40 8 (145+l)) 15 = true :=
  join_runs (n := 8) (m := 7) fine_lanes5a_head fine_lanes5a_tail

theorem fine_lanes5b_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (160+l)) 7 = true := by
  decide +kernel
theorem fine_lanes5b_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (160+(7+l))) 7 = true := by
  decide +kernel
theorem fine_lanes5b : Word22.each (fun l => rowOK fineRows 20 14 40 8 (160+l)) 14 = true :=
  join_runs (n := 7) (m := 7) fine_lanes5b_head fine_lanes5b_tail

end PacketFields
