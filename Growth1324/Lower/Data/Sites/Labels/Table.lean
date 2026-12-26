module

public import Growth1324.Lower.Data.Sites.Labels.Part000
public import Growth1324.Lower.Data.Sites.Labels.Part001
public import Growth1324.Lower.Data.Sites.Labels.Part002
public import Growth1324.Lower.Data.Sites.Labels.Part003
public import Growth1324.Lower.Data.Sites.Labels.Part004
public import Growth1324.Lower.Data.Sites.Labels.Part005
public import Growth1324.Lower.Data.Sites.Labels.Part006
public import Growth1324.Lower.Data.Sites.Labels.Part007
public import Growth1324.Lower.Data.Sites.Labels.Part008
public import Growth1324.Lower.Data.Sites.Labels.Part009
public import Growth1324.Lower.Data.Sites.Labels.Part010
public import Growth1324.Lower.Data.Sites.Labels.Part011
public import Growth1324.Lower.Data.Sites.Labels.Part012
public import Growth1324.Lower.Data.Sites.Labels.Part013
public import Growth1324.Lower.Data.Sites.Labels.Part014

/-! # The words of all 60000 labels

Fifteen parts under one root. `site_ok` says that every label is there with its three positive numbers at every site. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites : Bank := .fork 28671 (.fork 12287 (.fork 4095 sites0 (.fork 8191 sites1 sites2)) (.fork 20479 (.fork 16383 sites3 sites4) (.fork 24575 sites5 sites6))) (.fork 45055 (.fork 36863 (.fork 32767 sites7 sites8) (.fork 40959 sites9 sites10)) (.fork 53247 (.fork 49151 sites11 sites12) (.fork 57343 sites13 sites14)))

/-- Exactly the words 0 to 59999. -/
theorem sites_ok : holdsBy (fun _ ↦ siteOk) sites 0 60000 = true :=
  holdsBy_fork (holdsBy_fork (holdsBy_fork sites0_ok (holdsBy_fork sites1_ok sites2_ok)) (holdsBy_fork (holdsBy_fork sites3_ok sites4_ok) (holdsBy_fork sites5_ok sites6_ok))) (holdsBy_fork (holdsBy_fork (holdsBy_fork sites7_ok sites8_ok) (holdsBy_fork sites9_ok sites10_ok)) (holdsBy_fork (holdsBy_fork sites11_ok sites12_ok) (holdsBy_fork sites13_ok sites14_ok)))

theorem site_ok (p : ℕ) (hp : p < 60000) : siteOk (read sites p) = true := (holdsBy_read sites_ok (Nat.zero_le p) hp).2

theorem part0 (p : ℕ) (hi : p < 4096) : read sites p = read sites0 p :=
  (read_left (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_left (by omega)).trans <|
    rfl
theorem part1 (p : ℕ) (lo : 4096 ≤ p) (hi : p < 8192) : read sites p = read sites1 p :=
  (read_left (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    rfl
theorem part2 (p : ℕ) (lo : 8192 ≤ p) (hi : p < 12288) : read sites p = read sites2 p :=
  (read_left (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    rfl
theorem part3 (p : ℕ) (lo : 12288 ≤ p) (hi : p < 16384) : read sites p = read sites3 p :=
  (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_left (by omega)).trans <|
    rfl
theorem part4 (p : ℕ) (lo : 16384 ≤ p) (hi : p < 20480) : read sites p = read sites4 p :=
  (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    rfl
theorem part5 (p : ℕ) (lo : 20480 ≤ p) (hi : p < 24576) : read sites p = read sites5 p :=
  (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    rfl
theorem part6 (p : ℕ) (lo : 24576 ≤ p) (hi : p < 28672) : read sites p = read sites6 p :=
  (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    rfl
theorem part7 (p : ℕ) (lo : 28672 ≤ p) (hi : p < 32768) : read sites p = read sites7 p :=
  (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_left (by omega)).trans <|
    rfl
theorem part8 (p : ℕ) (lo : 32768 ≤ p) (hi : p < 36864) : read sites p = read sites8 p :=
  (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    rfl
theorem part9 (p : ℕ) (lo : 36864 ≤ p) (hi : p < 40960) : read sites p = read sites9 p :=
  (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    rfl
theorem part10 (p : ℕ) (lo : 40960 ≤ p) (hi : p < 45056) : read sites p = read sites10 p :=
  (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    rfl
theorem part11 (p : ℕ) (lo : 45056 ≤ p) (hi : p < 49152) : read sites p = read sites11 p :=
  (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_left (by omega)).trans <|
    rfl
theorem part12 (p : ℕ) (lo : 49152 ≤ p) (hi : p < 53248) : read sites p = read sites12 p :=
  (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    (read_right (by omega)).trans <|
    rfl
theorem part13 (p : ℕ) (lo : 53248 ≤ p) (hi : p < 57344) : read sites p = read sites13 p :=
  (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_left (by omega)).trans <|
    rfl
theorem part14 (p : ℕ) (lo : 57344 ≤ p) : read sites p = read sites14 p :=
  (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    (read_right (by omega)).trans <|
    rfl

end Domino.Motif.Bind.Rule.Lanes.Data
