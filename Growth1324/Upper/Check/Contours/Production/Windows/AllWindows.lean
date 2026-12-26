import Growth1324.Upper.Data.Facts.Contours.Fine.Part000
import Growth1324.Upper.Data.Facts.Contours.Fine.Part001
import Growth1324.Upper.Data.Facts.Contours.Fine.Part002
import Growth1324.Upper.Data.Facts.Contours.Fine.Part003
import Growth1324.Upper.Data.Facts.Contours.Fine.Part004
import Growth1324.Upper.Data.Facts.Contours.Fine.Part005
import Growth1324.Upper.Data.Facts.Contours.Fine.Part006
import Growth1324.Upper.Data.Facts.Contours.Fine.Part007
import Growth1324.Upper.Data.Facts.Contours.Fine.Part008
import Growth1324.Upper.Data.Facts.Contours.Fine.Part009
import Growth1324.Upper.Data.Facts.Contours.Fine.Part010
import Growth1324.Upper.Data.Facts.Contours.Fine.Part011
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part000
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part001
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part002
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part003
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part004
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part005
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part006
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part007
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part008
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part009
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part010
import Growth1324.Upper.Data.Facts.Contours.Coarse.Part011
import Growth1324.Upper.Check.Contours.Production.Windows.WholeTables

/-! All 186 light windows and the walk fields of `PacketJoin.Checks`. -/
namespace RealPacket
open Contour Folded.Order RealWalk
open PacketJoin (dims)
open TableCodec (Bank)

theorem all_fine (j : ℕ) (hj : j < 92) : FinePiece (256*j) 256 := by
  by_cases h0 : j = 0
  · subst h0; exact Windows.f0
  by_cases h1 : j = 1
  · subst h1; exact Windows.f1
  by_cases h2 : j = 2
  · subst h2; exact Windows.f2
  by_cases h3 : j = 3
  · subst h3; exact Windows.f3
  by_cases h4 : j = 4
  · subst h4; exact Windows.f4
  by_cases h5 : j = 5
  · subst h5; exact Windows.f5
  by_cases h6 : j = 6
  · subst h6; exact Windows.f6
  by_cases h7 : j = 7
  · subst h7; exact Windows.f7
  by_cases h8 : j = 8
  · subst h8; exact Windows.f8
  by_cases h9 : j = 9
  · subst h9; exact Windows.f9
  by_cases h10 : j = 10
  · subst h10; exact Windows.f10
  by_cases h11 : j = 11
  · subst h11; exact Windows.f11
  by_cases h12 : j = 12
  · subst h12; exact Windows.f12
  by_cases h13 : j = 13
  · subst h13; exact Windows.f13
  by_cases h14 : j = 14
  · subst h14; exact Windows.f14
  by_cases h15 : j = 15
  · subst h15; exact Windows.f15
  by_cases h16 : j = 16
  · subst h16; exact Windows.f16
  by_cases h17 : j = 17
  · subst h17; exact Windows.f17
  by_cases h18 : j = 18
  · subst h18; exact Windows.f18
  by_cases h19 : j = 19
  · subst h19; exact Windows.f19
  by_cases h20 : j = 20
  · subst h20; exact Windows.f20
  by_cases h21 : j = 21
  · subst h21; exact Windows.f21
  by_cases h22 : j = 22
  · subst h22; exact Windows.f22
  by_cases h23 : j = 23
  · subst h23; exact Windows.f23
  by_cases h24 : j = 24
  · subst h24; exact Windows.f24
  by_cases h25 : j = 25
  · subst h25; exact Windows.f25
  by_cases h26 : j = 26
  · subst h26; exact Windows.f26
  by_cases h27 : j = 27
  · subst h27; exact Windows.f27
  by_cases h28 : j = 28
  · subst h28; exact Windows.f28
  by_cases h29 : j = 29
  · subst h29; exact Windows.f29
  by_cases h30 : j = 30
  · subst h30; exact Windows.f30
  by_cases h31 : j = 31
  · subst h31; exact Windows.f31
  by_cases h32 : j = 32
  · subst h32; exact Windows.f32
  by_cases h33 : j = 33
  · subst h33; exact Windows.f33
  by_cases h34 : j = 34
  · subst h34; exact Windows.f34
  by_cases h35 : j = 35
  · subst h35; exact Windows.f35
  by_cases h36 : j = 36
  · subst h36; exact Windows.f36
  by_cases h37 : j = 37
  · subst h37; exact Windows.f37
  by_cases h38 : j = 38
  · subst h38; exact Windows.f38
  by_cases h39 : j = 39
  · subst h39; exact Windows.f39
  by_cases h40 : j = 40
  · subst h40; exact Windows.f40
  by_cases h41 : j = 41
  · subst h41; exact Windows.f41
  by_cases h42 : j = 42
  · subst h42; exact Windows.f42
  by_cases h43 : j = 43
  · subst h43; exact Windows.f43
  by_cases h44 : j = 44
  · subst h44; exact Windows.f44
  by_cases h45 : j = 45
  · subst h45; exact Windows.f45
  by_cases h46 : j = 46
  · subst h46; exact Windows.f46
  by_cases h47 : j = 47
  · subst h47; exact Windows.f47
  by_cases h48 : j = 48
  · subst h48; exact Windows.f48
  by_cases h49 : j = 49
  · subst h49; exact Windows.f49
  by_cases h50 : j = 50
  · subst h50; exact Windows.f50
  by_cases h51 : j = 51
  · subst h51; exact Windows.f51
  by_cases h52 : j = 52
  · subst h52; exact Windows.f52
  by_cases h53 : j = 53
  · subst h53; exact Windows.f53
  by_cases h54 : j = 54
  · subst h54; exact Windows.f54
  by_cases h55 : j = 55
  · subst h55; exact Windows.f55
  by_cases h56 : j = 56
  · subst h56; exact Windows.f56
  by_cases h57 : j = 57
  · subst h57; exact Windows.f57
  by_cases h58 : j = 58
  · subst h58; exact Windows.f58
  by_cases h59 : j = 59
  · subst h59; exact Windows.f59
  by_cases h60 : j = 60
  · subst h60; exact Windows.f60
  by_cases h61 : j = 61
  · subst h61; exact Windows.f61
  by_cases h62 : j = 62
  · subst h62; exact Windows.f62
  by_cases h63 : j = 63
  · subst h63; exact Windows.f63
  by_cases h64 : j = 64
  · subst h64; exact Windows.f64
  by_cases h65 : j = 65
  · subst h65; exact Windows.f65
  by_cases h66 : j = 66
  · subst h66; exact Windows.f66
  by_cases h67 : j = 67
  · subst h67; exact Windows.f67
  by_cases h68 : j = 68
  · subst h68; exact Windows.f68
  by_cases h69 : j = 69
  · subst h69; exact Windows.f69
  by_cases h70 : j = 70
  · subst h70; exact Windows.f70
  by_cases h71 : j = 71
  · subst h71; exact Windows.f71
  by_cases h72 : j = 72
  · subst h72; exact Windows.f72
  by_cases h73 : j = 73
  · subst h73; exact Windows.f73
  by_cases h74 : j = 74
  · subst h74; exact Windows.f74
  by_cases h75 : j = 75
  · subst h75; exact Windows.f75
  by_cases h76 : j = 76
  · subst h76; exact Windows.f76
  by_cases h77 : j = 77
  · subst h77; exact Windows.f77
  by_cases h78 : j = 78
  · subst h78; exact Windows.f78
  by_cases h79 : j = 79
  · subst h79; exact Windows.f79
  by_cases h80 : j = 80
  · subst h80; exact Windows.f80
  by_cases h81 : j = 81
  · subst h81; exact Windows.f81
  by_cases h82 : j = 82
  · subst h82; exact Windows.f82
  by_cases h83 : j = 83
  · subst h83; exact Windows.f83
  by_cases h84 : j = 84
  · subst h84; exact Windows.f84
  by_cases h85 : j = 85
  · subst h85; exact Windows.f85
  by_cases h86 : j = 86
  · subst h86; exact Windows.f86
  by_cases h87 : j = 87
  · subst h87; exact Windows.f87
  by_cases h88 : j = 88
  · subst h88; exact Windows.f88
  by_cases h89 : j = 89
  · subst h89; exact Windows.f89
  by_cases h90 : j = 90
  · subst h90; exact Windows.f90
  by_cases h91 : j = 91
  · subst h91; exact Windows.f91
  omega

theorem all_coarse (j : ℕ) (hj : j < 92) : CoarsePiece (256*j) 256 := by
  by_cases h0 : j = 0
  · subst h0; exact Windows.c0
  by_cases h1 : j = 1
  · subst h1; exact Windows.c1
  by_cases h2 : j = 2
  · subst h2; exact Windows.c2
  by_cases h3 : j = 3
  · subst h3; exact Windows.c3
  by_cases h4 : j = 4
  · subst h4; exact Windows.c4
  by_cases h5 : j = 5
  · subst h5; exact Windows.c5
  by_cases h6 : j = 6
  · subst h6; exact Windows.c6
  by_cases h7 : j = 7
  · subst h7; exact Windows.c7
  by_cases h8 : j = 8
  · subst h8; exact Windows.c8
  by_cases h9 : j = 9
  · subst h9; exact Windows.c9
  by_cases h10 : j = 10
  · subst h10; exact Windows.c10
  by_cases h11 : j = 11
  · subst h11; exact Windows.c11
  by_cases h12 : j = 12
  · subst h12; exact Windows.c12
  by_cases h13 : j = 13
  · subst h13; exact Windows.c13
  by_cases h14 : j = 14
  · subst h14; exact Windows.c14
  by_cases h15 : j = 15
  · subst h15; exact Windows.c15
  by_cases h16 : j = 16
  · subst h16; exact Windows.c16
  by_cases h17 : j = 17
  · subst h17; exact Windows.c17
  by_cases h18 : j = 18
  · subst h18; exact Windows.c18
  by_cases h19 : j = 19
  · subst h19; exact Windows.c19
  by_cases h20 : j = 20
  · subst h20; exact Windows.c20
  by_cases h21 : j = 21
  · subst h21; exact Windows.c21
  by_cases h22 : j = 22
  · subst h22; exact Windows.c22
  by_cases h23 : j = 23
  · subst h23; exact Windows.c23
  by_cases h24 : j = 24
  · subst h24; exact Windows.c24
  by_cases h25 : j = 25
  · subst h25; exact Windows.c25
  by_cases h26 : j = 26
  · subst h26; exact Windows.c26
  by_cases h27 : j = 27
  · subst h27; exact Windows.c27
  by_cases h28 : j = 28
  · subst h28; exact Windows.c28
  by_cases h29 : j = 29
  · subst h29; exact Windows.c29
  by_cases h30 : j = 30
  · subst h30; exact Windows.c30
  by_cases h31 : j = 31
  · subst h31; exact Windows.c31
  by_cases h32 : j = 32
  · subst h32; exact Windows.c32
  by_cases h33 : j = 33
  · subst h33; exact Windows.c33
  by_cases h34 : j = 34
  · subst h34; exact Windows.c34
  by_cases h35 : j = 35
  · subst h35; exact Windows.c35
  by_cases h36 : j = 36
  · subst h36; exact Windows.c36
  by_cases h37 : j = 37
  · subst h37; exact Windows.c37
  by_cases h38 : j = 38
  · subst h38; exact Windows.c38
  by_cases h39 : j = 39
  · subst h39; exact Windows.c39
  by_cases h40 : j = 40
  · subst h40; exact Windows.c40
  by_cases h41 : j = 41
  · subst h41; exact Windows.c41
  by_cases h42 : j = 42
  · subst h42; exact Windows.c42
  by_cases h43 : j = 43
  · subst h43; exact Windows.c43
  by_cases h44 : j = 44
  · subst h44; exact Windows.c44
  by_cases h45 : j = 45
  · subst h45; exact Windows.c45
  by_cases h46 : j = 46
  · subst h46; exact Windows.c46
  by_cases h47 : j = 47
  · subst h47; exact Windows.c47
  by_cases h48 : j = 48
  · subst h48; exact Windows.c48
  by_cases h49 : j = 49
  · subst h49; exact Windows.c49
  by_cases h50 : j = 50
  · subst h50; exact Windows.c50
  by_cases h51 : j = 51
  · subst h51; exact Windows.c51
  by_cases h52 : j = 52
  · subst h52; exact Windows.c52
  by_cases h53 : j = 53
  · subst h53; exact Windows.c53
  by_cases h54 : j = 54
  · subst h54; exact Windows.c54
  by_cases h55 : j = 55
  · subst h55; exact Windows.c55
  by_cases h56 : j = 56
  · subst h56; exact Windows.c56
  by_cases h57 : j = 57
  · subst h57; exact Windows.c57
  by_cases h58 : j = 58
  · subst h58; exact Windows.c58
  by_cases h59 : j = 59
  · subst h59; exact Windows.c59
  by_cases h60 : j = 60
  · subst h60; exact Windows.c60
  by_cases h61 : j = 61
  · subst h61; exact Windows.c61
  by_cases h62 : j = 62
  · subst h62; exact Windows.c62
  by_cases h63 : j = 63
  · subst h63; exact Windows.c63
  by_cases h64 : j = 64
  · subst h64; exact Windows.c64
  by_cases h65 : j = 65
  · subst h65; exact Windows.c65
  by_cases h66 : j = 66
  · subst h66; exact Windows.c66
  by_cases h67 : j = 67
  · subst h67; exact Windows.c67
  by_cases h68 : j = 68
  · subst h68; exact Windows.c68
  by_cases h69 : j = 69
  · subst h69; exact Windows.c69
  by_cases h70 : j = 70
  · subst h70; exact Windows.c70
  by_cases h71 : j = 71
  · subst h71; exact Windows.c71
  by_cases h72 : j = 72
  · subst h72; exact Windows.c72
  by_cases h73 : j = 73
  · subst h73; exact Windows.c73
  by_cases h74 : j = 74
  · subst h74; exact Windows.c74
  by_cases h75 : j = 75
  · subst h75; exact Windows.c75
  by_cases h76 : j = 76
  · subst h76; exact Windows.c76
  by_cases h77 : j = 77
  · subst h77; exact Windows.c77
  by_cases h78 : j = 78
  · subst h78; exact Windows.c78
  by_cases h79 : j = 79
  · subst h79; exact Windows.c79
  by_cases h80 : j = 80
  · subst h80; exact Windows.c80
  by_cases h81 : j = 81
  · subst h81; exact Windows.c81
  by_cases h82 : j = 82
  · subst h82; exact Windows.c82
  by_cases h83 : j = 83
  · subst h83; exact Windows.c83
  by_cases h84 : j = 84
  · subst h84; exact Windows.c84
  by_cases h85 : j = 85
  · subst h85; exact Windows.c85
  by_cases h86 : j = 86
  · subst h86; exact Windows.c86
  by_cases h87 : j = 87
  · subst h87; exact Windows.c87
  by_cases h88 : j = 88
  · subst h88; exact Windows.c88
  by_cases h89 : j = 89
  · subst h89; exact Windows.c89
  by_cases h90 : j = 90
  · subst h90; exact Windows.c90
  by_cases h91 : j = 91
  · subst h91; exact Windows.c91
  omega

attribute [local irreducible] stepF stepC goodP goodC fineP coarseP point Coarse.point

variable (Y : PacketJoin.Tables)

/-- **The field `step` of `PacketJoin.Checks`,** all 93 windows of both tiers, with no premise. -/
theorem step (t : Bool) (j : ℕ) (hj : j < PacketJoin.steps (X (whole Y))) :
    TierWalk.lightWindow (PacketJoin.input (X (whole Y))) t (X (whole Y)).stateCount (X (whole Y)).cap j
      (cuts (whole Y) t j) = some (cuts (whole Y) t (j+1)) := by
  rw [steps_eq] at hj
  by_cases b : j < 92
  · have size : 256 = min 256 (23714-j*256) := by omega
    cases t with
    | false =>
      exact window_of (whole Y) false hj size (all_fine j b) (step_fine (whole Y)) rfl (site_fine Y)
    | true =>
      exact window_of (whole Y) true hj size (all_coarse j b) (step_coarse Y) rfl (site_coarse Y)
  · obtain rfl : j = 92 := by omega
    have size : 162 = min 256 (23714-92*256) := by decide
    cases t with
    | false =>
      exact window_of (whole Y) false hj size Windows.f92 (step_fine (whole Y)) rfl (site_fine Y)
    | true =>
      exact window_of (whole Y) true hj size Windows.c92 (step_coarse Y) rfl (site_coarse Y)

/-- Replace `path`, `pos`, `first`, `last` and `step` in a complete `Checks` proof for an existing cursor family. The input `k`
supplies the fields of the other units. -/
theorem checks_walks {c : Bool → ℕ → TierWalk.Cursor} (k : PacketJoin.Checks (X (whole Y)) c) :
    PacketJoin.Checks (X (whole Y)) (cuts (whole Y)) :=
  { k with
    path := path (whole Y)
    pos := pos (whole Y)
    first := first (whole Y)
    last := last (whole Y)
    step := step Y }

end RealPacket
