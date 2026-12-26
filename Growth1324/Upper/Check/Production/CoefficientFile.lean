import Growth1324.Upper.Data.Sites.Factors
import Growth1324.Upper.Check.Rows.Decode.Bytes
import Growth1324.Upper.Check.Walks.TableTree

/-! The coefficient file of the packet and of the row windows: one constant for both.

`mapsFile` has 43196 entries in 43 chunks of 1024. There is no second form of these numbers. The
file has a fixed length, and `maps_value` proves two residues of its joined chunks. Two numbers with
these residues agree modulo a number above `2^1127`. -/

namespace PacketJoin
open PayTab (Tab)

/-- A record file whose chunks come from a tree of height `d`. -/
def fileOf (n per d : ℕ) (parts : Tab ℕ) : Decode.File :=
  ⟨n,per,fun k => P9Leaf.force k fun k => parts.get 0 d k⟩

/-- Eight chunks, a tree of height 3. -/
def eight (a b c d e f g h : ℕ) : Tab ℕ :=
  .node (.node (.node (.leaf a) (.leaf b)) (.node (.leaf c) (.leaf d)))
    (.node (.node (.leaf e) (.leaf f)) (.node (.leaf g) (.leaf h)))

open PacketRaw in
/-- The 43 chunks in a tree of height 6. -/
noncomputable def mapsTree : Tab ℕ :=
  .node
    (.node
      (.node
        (eight mapsPart00 mapsPart01 mapsPart02 mapsPart03 mapsPart04 mapsPart05 mapsPart06 mapsPart07)
        (eight mapsPart08 mapsPart09 mapsPart10 mapsPart11 mapsPart12 mapsPart13 mapsPart14 mapsPart15))
      (.node
        (eight mapsPart16 mapsPart17 mapsPart18 mapsPart19 mapsPart20 mapsPart21 mapsPart22 mapsPart23)
        (eight mapsPart24 mapsPart25 mapsPart26 mapsPart27 mapsPart28 mapsPart29 mapsPart30 mapsPart31)))
    (.node
      (.node
        (eight mapsPart32 mapsPart33 mapsPart34 mapsPart35 mapsPart36 mapsPart37 mapsPart38 mapsPart39)
        (.node
          (.node (.node (.leaf mapsPart40) (.leaf mapsPart41)) (.node (.leaf mapsPart42) (.leaf 0)))
          (.leaf 0)))
      (.leaf 0))

/-- **The coefficient file,** 43196 entries of 8 bytes in chunks of 1024. -/
noncomputable def mapsFile : Decode.File := fileOf 43196 1024 6 mapsTree

theorem maps_sizes : mapsFile.n = 43196 ∧ mapsFile.per = 1024 := ⟨rfl,rfl⟩

/-- No chunk holds more than its 1024 entries. -/
theorem maps_small :
    P9Leaf.each (fun k => Nat.blt (mapsFile.chunk k) (Nat.pow 2 65536)) 43 = true := by
  decide +kernel

/-- The last entry is stored, and nothing follows it. -/
theorem maps_end : mapsFile.get 8 43195 ≠ 0 ∧
    Nat.blt (mapsFile.chunk 42) (Nat.pow 2 12032) = true ∧ mapsFile.chunk 43 = 0 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- The chunks as one number. -/
noncomputable def mapsWhole : ℕ := Decode.join 65536 mapsFile.chunk 43

/-- **The exact values.** Two numbers with these residues agree modulo a number above `2^1127`.
Another file with these residues would differ from this one by a multiple of that number. -/
theorem maps_value :
    mapsWhole % (2^521-1) = 0x1556ddde2089662a77bf827d6f4b5db273680094c6406a71e84f59f2011e41c6e2d7656035b41ed452b66c33069aa3bf2608a782b81650aa7e34252a6923bcf4778 ∧
      mapsWhole % (2^607-1) = 0x5480f8deeb7e08441ab03cddb57348ab1c5b41d784341248285449af522ee1e16664c9cefa50cffebf5a18bcafb5356bcd61d4309a9df27eec498e47e4e99be209cc37aed73432c6cf9f18ca := by
  constructor <;> decide +kernel

end PacketJoin
