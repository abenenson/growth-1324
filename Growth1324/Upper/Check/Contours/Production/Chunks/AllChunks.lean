import Growth1324.Upper.Data.Facts.Contours.Chunks.Part000
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part001
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part002
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part003
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part004
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part005
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part006
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part007
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part008
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part009
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part010
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part011
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part012
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part013
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part014
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part015
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part016
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part017
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part018
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part019
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part020
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part021
import Growth1324.Upper.Data.Facts.Contours.Chunks.Part022
import Growth1324.Upper.Check.Contours.Production.Chunks.PathFields

/-! All 93 contour chunks and the field `path` of `PacketJoin.Checks`. -/
namespace RealPacket
open Contour ContourParts RealWalk

theorem chunk25_good : Good 25 256 :=
  good_full (j := 25) chunk25_a chunk25_b chunk25_c chunk25_d chunk25_walk

theorem all_good (j : ℕ) (hj : j < 92) : Good j 256 := by
  by_cases h0 : j = 0
  · subst h0; exact Chunks.chunk0
  by_cases h1 : j = 1
  · subst h1; exact Chunks.chunk1
  by_cases h2 : j = 2
  · subst h2; exact Chunks.chunk2
  by_cases h3 : j = 3
  · subst h3; exact Chunks.chunk3
  by_cases h4 : j = 4
  · subst h4; exact Chunks.chunk4
  by_cases h5 : j = 5
  · subst h5; exact Chunks.chunk5
  by_cases h6 : j = 6
  · subst h6; exact Chunks.chunk6
  by_cases h7 : j = 7
  · subst h7; exact Chunks.chunk7
  by_cases h8 : j = 8
  · subst h8; exact Chunks.chunk8
  by_cases h9 : j = 9
  · subst h9; exact Chunks.chunk9
  by_cases h10 : j = 10
  · subst h10; exact Chunks.chunk10
  by_cases h11 : j = 11
  · subst h11; exact Chunks.chunk11
  by_cases h12 : j = 12
  · subst h12; exact Chunks.chunk12
  by_cases h13 : j = 13
  · subst h13; exact Chunks.chunk13
  by_cases h14 : j = 14
  · subst h14; exact Chunks.chunk14
  by_cases h15 : j = 15
  · subst h15; exact Chunks.chunk15
  by_cases h16 : j = 16
  · subst h16; exact Chunks.chunk16
  by_cases h17 : j = 17
  · subst h17; exact Chunks.chunk17
  by_cases h18 : j = 18
  · subst h18; exact Chunks.chunk18
  by_cases h19 : j = 19
  · subst h19; exact Chunks.chunk19
  by_cases h20 : j = 20
  · subst h20; exact Chunks.chunk20
  by_cases h21 : j = 21
  · subst h21; exact Chunks.chunk21
  by_cases h22 : j = 22
  · subst h22; exact Chunks.chunk22
  by_cases h23 : j = 23
  · subst h23; exact Chunks.chunk23
  by_cases h24 : j = 24
  · subst h24; exact Chunks.chunk24
  by_cases h25 : j = 25
  · subst h25; exact chunk25_good
  by_cases h26 : j = 26
  · subst h26; exact Chunks.chunk26
  by_cases h27 : j = 27
  · subst h27; exact Chunks.chunk27
  by_cases h28 : j = 28
  · subst h28; exact Chunks.chunk28
  by_cases h29 : j = 29
  · subst h29; exact Chunks.chunk29
  by_cases h30 : j = 30
  · subst h30; exact Chunks.chunk30
  by_cases h31 : j = 31
  · subst h31; exact Chunks.chunk31
  by_cases h32 : j = 32
  · subst h32; exact Chunks.chunk32
  by_cases h33 : j = 33
  · subst h33; exact Chunks.chunk33
  by_cases h34 : j = 34
  · subst h34; exact Chunks.chunk34
  by_cases h35 : j = 35
  · subst h35; exact Chunks.chunk35
  by_cases h36 : j = 36
  · subst h36; exact Chunks.chunk36
  by_cases h37 : j = 37
  · subst h37; exact Chunks.chunk37
  by_cases h38 : j = 38
  · subst h38; exact Chunks.chunk38
  by_cases h39 : j = 39
  · subst h39; exact Chunks.chunk39
  by_cases h40 : j = 40
  · subst h40; exact Chunks.chunk40
  by_cases h41 : j = 41
  · subst h41; exact Chunks.chunk41
  by_cases h42 : j = 42
  · subst h42; exact Chunks.chunk42
  by_cases h43 : j = 43
  · subst h43; exact Chunks.chunk43
  by_cases h44 : j = 44
  · subst h44; exact Chunks.chunk44
  by_cases h45 : j = 45
  · subst h45; exact Chunks.chunk45
  by_cases h46 : j = 46
  · subst h46; exact Chunks.chunk46
  by_cases h47 : j = 47
  · subst h47; exact Chunks.chunk47
  by_cases h48 : j = 48
  · subst h48; exact Chunks.chunk48
  by_cases h49 : j = 49
  · subst h49; exact Chunks.chunk49
  by_cases h50 : j = 50
  · subst h50; exact Chunks.chunk50
  by_cases h51 : j = 51
  · subst h51; exact Chunks.chunk51
  by_cases h52 : j = 52
  · subst h52; exact Chunks.chunk52
  by_cases h53 : j = 53
  · subst h53; exact Chunks.chunk53
  by_cases h54 : j = 54
  · subst h54; exact Chunks.chunk54
  by_cases h55 : j = 55
  · subst h55; exact Chunks.chunk55
  by_cases h56 : j = 56
  · subst h56; exact Chunks.chunk56
  by_cases h57 : j = 57
  · subst h57; exact Chunks.chunk57
  by_cases h58 : j = 58
  · subst h58; exact Chunks.chunk58
  by_cases h59 : j = 59
  · subst h59; exact Chunks.chunk59
  by_cases h60 : j = 60
  · subst h60; exact Chunks.chunk60
  by_cases h61 : j = 61
  · subst h61; exact Chunks.chunk61
  by_cases h62 : j = 62
  · subst h62; exact Chunks.chunk62
  by_cases h63 : j = 63
  · subst h63; exact Chunks.chunk63
  by_cases h64 : j = 64
  · subst h64; exact Chunks.chunk64
  by_cases h65 : j = 65
  · subst h65; exact Chunks.chunk65
  by_cases h66 : j = 66
  · subst h66; exact Chunks.chunk66
  by_cases h67 : j = 67
  · subst h67; exact Chunks.chunk67
  by_cases h68 : j = 68
  · subst h68; exact Chunks.chunk68
  by_cases h69 : j = 69
  · subst h69; exact Chunks.chunk69
  by_cases h70 : j = 70
  · subst h70; exact Chunks.chunk70
  by_cases h71 : j = 71
  · subst h71; exact Chunks.chunk71
  by_cases h72 : j = 72
  · subst h72; exact Chunks.chunk72
  by_cases h73 : j = 73
  · subst h73; exact Chunks.chunk73
  by_cases h74 : j = 74
  · subst h74; exact Chunks.chunk74
  by_cases h75 : j = 75
  · subst h75; exact Chunks.chunk75
  by_cases h76 : j = 76
  · subst h76; exact Chunks.chunk76
  by_cases h77 : j = 77
  · subst h77; exact Chunks.chunk77
  by_cases h78 : j = 78
  · subst h78; exact Chunks.chunk78
  by_cases h79 : j = 79
  · subst h79; exact Chunks.chunk79
  by_cases h80 : j = 80
  · subst h80; exact Chunks.chunk80
  by_cases h81 : j = 81
  · subst h81; exact Chunks.chunk81
  by_cases h82 : j = 82
  · subst h82; exact Chunks.chunk82
  by_cases h83 : j = 83
  · subst h83; exact Chunks.chunk83
  by_cases h84 : j = 84
  · subst h84; exact Chunks.chunk84
  by_cases h85 : j = 85
  · subst h85; exact Chunks.chunk85
  by_cases h86 : j = 86
  · subst h86; exact Chunks.chunk86
  by_cases h87 : j = 87
  · subst h87; exact Chunks.chunk87
  by_cases h88 : j = 88
  · subst h88; exact Chunks.chunk88
  by_cases h89 : j = 89
  · subst h89; exact Chunks.chunk89
  by_cases h90 : j = 90
  · subst h90; exact Chunks.chunk90
  by_cases h91 : j = 91
  · subst h91; exact Chunks.chunk91
  omega

theorem last_good : Good 92 162 := Chunks.chunk92

variable (Y : PacketJoin.Tables)

theorem chunk_of {j n : ℕ} (pos : 0 < n) (le : n ≤ 256) (size : 256*j+n ≤ N) (h : Good j n) :
    ChunkAt Y j n := by
  rw [ChunkAt,dir_fill]
  exact slice_ok (loose Y) phi_small pos le size h.2 fun i l r => by
    rw [first_weight Y]
    exact h.1 i l r

/-- **The field `path` of `PacketJoin.Checks`,** from all 93 chunks and with no premise. -/
theorem path : Receipts (PacketJoin.bank (X Y)).book (X Y).tree (PacketJoin.dir (X Y)) (X Y).cc
    (X Y).ns :=
  path_of Y (fun j hj => chunk_of Y (by decide) (Nat.le_refl 256)
      (show 256*j+256 ≤ 23714 by omega) (all_good j hj))
    (chunk_of Y (by decide) (by decide) (by decide) last_good)

/-- Every record of the table has passed its test. -/
theorem all_facts (i : ℕ) (hi : i < N) :
    Facts (F := _root_.Tables.phi) RealWalk.real (qOf (RealWalk.real.node 10)) i := by
  have hi : i < 23714 := hi
  apply facts
  by_cases l : i < 23552
  · exact (all_good (i/256) (by omega)).1 i (by omega) (by omega)
  · exact last_good.1 i (by omega) (by omega)

end RealPacket
