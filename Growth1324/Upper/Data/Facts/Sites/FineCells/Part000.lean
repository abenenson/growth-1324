import Growth1324.Upper.Check.SiteWalk.Cells.LaneRuns

/-! Fine cells, lanes 0 to 28: 4640 cells. -/
namespace PacketFields

theorem fine_lanes0a_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (0+l)) 8 = true := by
  decide +kernel
theorem fine_lanes0a_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (0+(8+l))) 7 = true := by
  decide +kernel
theorem fine_lanes0a : Word22.each (fun l => rowOK fineRows 20 14 40 8 (0+l)) 15 = true :=
  join_runs (n := 8) (m := 7) fine_lanes0a_head fine_lanes0a_tail

theorem fine_lanes0b_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (15+l)) 7 = true := by
  decide +kernel
theorem fine_lanes0b_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (15+(7+l))) 7 = true := by
  decide +kernel
theorem fine_lanes0b : Word22.each (fun l => rowOK fineRows 20 14 40 8 (15+l)) 14 = true :=
  join_runs (n := 7) (m := 7) fine_lanes0b_head fine_lanes0b_tail

end PacketFields
