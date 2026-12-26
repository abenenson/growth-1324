import Growth1324.Upper.Check.SiteWalk.Cells.LaneRuns

/-! Fine cells, lanes 58 to 86: 4640 cells. -/
namespace PacketFields

theorem fine_lanes2a_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (58+l)) 8 = true := by
  decide +kernel
theorem fine_lanes2a_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (58+(8+l))) 7 = true := by
  decide +kernel
theorem fine_lanes2a : Word22.each (fun l => rowOK fineRows 20 14 40 8 (58+l)) 15 = true :=
  join_runs (n := 8) (m := 7) fine_lanes2a_head fine_lanes2a_tail

theorem fine_lanes2b_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (73+l)) 7 = true := by
  decide +kernel
theorem fine_lanes2b_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (73+(7+l))) 7 = true := by
  decide +kernel
theorem fine_lanes2b : Word22.each (fun l => rowOK fineRows 20 14 40 8 (73+l)) 14 = true :=
  join_runs (n := 7) (m := 7) fine_lanes2b_head fine_lanes2b_tail

end PacketFields
