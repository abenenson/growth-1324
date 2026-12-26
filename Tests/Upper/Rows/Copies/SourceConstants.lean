import Growth1324.Upper.Check.Rows.Copies.Shared.EntrySizes
import Growth1324.Upper.Check.Production.IntegerTables

/-! Four constants of the packet against integers that are written out here:
records 32112, 161, 35256 and 42236 of the coefficient file. -/
namespace SharedRead
open PacketJoin Assembly

variable {X : Tables}

theorem record_value {q i : ℕ} {v : ℤ} (h : X.files.maps = mapsFile) (hi : i < 1024)
    (ha : 1024*q+i < 43196) (e : (raw (mapsFile.chunk q) i : ℤ) - mid = v) :
    Decode.mapZ X.files (1024*q+i) = v := (mapZ_chunk h rfl hi ha).trans e

/-- Field 0 of the copy vector. -/
theorem vector_value (h : X.files.maps = mapsFile) : (copyLayout X).V 0 = 302204573 :=
  record_value (q := 31) (i := 368) h (by decide) (by decide) (by decide +kernel)

/-- Output slot 0, row 1, against column 1 of read slot 0 in the fine tier. -/
theorem table_value (h : X.files.maps = mapsFile) :
    (core X false).A ((0 : Fin 8),(1 : Fin 20)) ((0 : Fin 8),(1 : Fin 20)) = 532167159279 :=
  record_value (q := 0) (i := 161) h (by decide) (by decide) (by decide +kernel)

/-- The first entry of the fine gauge norm. -/
theorem gauge_value (h : X.files.maps = mapsFile) :
    (core X false).H (0 : Fin 14) ((0 : Fin 8),(0 : Fin 20)) = -24108831348 :=
  record_value (q := 34) (i := 440) h (by decide) (by decide) (by decide +kernel)

/-- The first diagonal entry of the copy norm. -/
theorem diagonal_value (h : X.files.maps = mapsFile) : copyRow X 10 0 = 109951163 :=
  record_value (q := 41) (i := 252) h (by decide) (by decide) (by decide +kernel)

end SharedRead
