module

public import Growth1324.Lower.MaskedJoins
public import Growth1324.Lower.RoundedParents.RunOrder

@[expose] public section

/-!
# Ordered parent projections for the masked join model

Use `trees hm S` and `reading hm S` for a cap `m ≥ 2` and a reference
alphabet `S`. Install `index_finite hm S` locally when a finite index
instance is required. A sample may use any finite alphabet. Only the
analytic hypotheses of the limiting model remain parameters below.
-/
namespace Growth1324.Lower.RoundedParents
open TreeGaps BlockRenewal VectorSupport Filter Topology
noncomputable section
variable {m : ℕ} (hm : 2 ≤ m) (S : Finset Tree) {p : ℝ}

/-- The legality field is uniform in the actual sample alphabet F. -/
def sample (F : Finset Tree) (r : ℝ) (pos : 0 < r) (lt : r < p) :
    MaskedJoins.Sample (reading hm S) p :=
  ⟨F, r, pos, lt, excludes hm S F⟩

/-- Assemble the sample family from its radii and entrywise limit. -/
def data (F : ℕ → Finset Tree) (r : ℕ → ℝ) (pos : ∀ n, 0 < r n)
    (lt : ∀ n, r n < p) (inc : Monotone r) (rad : Tendsto r atTop (𝓝 p))
    (lim : MaskedJoins.Table (trees hm S))
    (entries : ∀ k, Tendsto (fun n => (sample hm S (F n) (r n) (pos n) (lt n)).table k)
      atTop (𝓝 (lim k)))
    (positive : 0 < lim (MaskedJoins.ss (trees hm S))) :
    MaskedJoins.Data (reading hm S) p :=
  ⟨fun n => sample hm S (F n) (r n) (pos n) (lt n), inc, rad, lim, entries, positive⟩

/-- On the endpoint alphabet, take the compulsory X root and retain
every Y rank of the very same tree. -/
def jointRoot (d : Tree) : JointPick (trees hm S) Set.univ d :=
  ⟨(root d, entire d), rfl, trivial, stat_root true d, entire_stat false d⟩

/-- The endpoint alphabet consists of all true trees. The remaining
sum is over the actual pairs of choices on a common tree. -/
def expansion (D : MaskedJoins.Data (reading hm S) p)
    (column : ∀ J : Index (trees hm S), ∀ d ∈ J.val,
      HasSum (fun z : JointPick (trees hm S) Set.univ d => DecoratedStacks.B p [z.val.2.tree])
        (MaskedJoins.entry D.limit d (trees hm S).single)) :
    D.Expansion where
  alphabet := Set.univ
  full _ d _ := full hm S d
  column := column

end
end Growth1324.Lower.RoundedParents
