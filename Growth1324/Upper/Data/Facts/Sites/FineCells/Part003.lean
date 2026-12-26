import Growth1324.Upper.Check.SiteWalk.Cells.LaneRuns

/-! Fine cells, lanes 87 to 115: 4640 cells. -/
namespace PacketFields

theorem fine_lanes3a_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (87+l)) 8 = true := by
  decide +kernel
theorem fine_lanes3a_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (87+(8+l))) 7 = true := by
  decide +kernel
theorem fine_lanes3a : Word22.each (fun l => rowOK fineRows 20 14 40 8 (87+l)) 15 = true :=
  join_runs (n := 8) (m := 7) fine_lanes3a_head fine_lanes3a_tail

theorem fine_lanes3b_head : Word22.each (fun l => rowOK fineRows 20 14 40 8 (102+l)) 7 = true := by
  decide +kernel
theorem fine_lanes3b_tail :
    Word22.each (fun l => rowOK fineRows 20 14 40 8 (102+(7+l))) 7 = true := by
  decide +kernel
theorem fine_lanes3b : Word22.each (fun l => rowOK fineRows 20 14 40 8 (102+l)) 14 = true :=
  join_runs (n := 7) (m := 7) fine_lanes3b_head fine_lanes3b_tail

end PacketFields
