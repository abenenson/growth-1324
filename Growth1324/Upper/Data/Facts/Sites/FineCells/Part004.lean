import Growth1324.Upper.Check.SiteWalk.Cells.LaneRuns

/-! Fine cells, lanes 116 to 144: 4640 cells. -/
namespace PacketFields

theorem fine_lanes4a_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (116+l)) 8 = true := by
  decide +kernel
theorem fine_lanes4a_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (116+(8+l))) 7 = true := by
  decide +kernel
theorem fine_lanes4a : Word22.each (fun l => rowOK fineRows 20 14 40 8 (116+l)) 15 = true :=
  join_runs (n := 8) (m := 7) fine_lanes4a_head fine_lanes4a_tail

theorem fine_lanes4b_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (131+l)) 7 = true := by
  decide +kernel
theorem fine_lanes4b_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (131+(7+l))) 7 = true := by
  decide +kernel
theorem fine_lanes4b : Word22.each (fun l => rowOK fineRows 20 14 40 8 (131+l)) 14 = true :=
  join_runs (n := 7) (m := 7) fine_lanes4b_head fine_lanes4b_tail

end PacketFields
