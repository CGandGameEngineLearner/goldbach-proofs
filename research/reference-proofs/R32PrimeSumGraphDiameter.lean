module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! A finite prime-pair criterion for the paths in the R32 prime-sum graph. -/

@[expose] public section

namespace PrimeSumGraphDiameter

def CommonNeighbor (n u v : ℕ) : Prop :=
  ∃ w ∈ Finset.Icc 1 n, (u + w).Prime ∧ (w + v).Prime

def ShortPath (n u v : ℕ) : Prop :=
  (u + v).Prime ∨ CommonNeighbor n u v ∨
    ∃ a ∈ Finset.Icc 1 n, ∃ b ∈ Finset.Icc 1 n,
      (u + a).Prime ∧ (a + b).Prime ∧ (b + v).Prime

def DiameterThree (n : ℕ) : Prop :=
  (∀ u ∈ Finset.Icc 1 n, ∀ v ∈ Finset.Icc 1 n, u ≠ v → ShortPath n u v) ∧
  (∃ u ∈ Finset.Icc 1 n, ∃ v ∈ Finset.Icc 1 n,
    u ≠ v ∧ ¬ (u + v).Prime ∧ ¬ CommonNeighbor n u v)

/-- For each even separation, every admissible interval contains the lower prime of a pair. -/
def PrimePairs (n : ℕ) : Prop :=
  ∀ u d : ℕ, 1 ≤ u → 0 < d → Even d → u + d ≤ n →
    ∃ p : ℕ, u < p ∧ p ≤ u + n ∧ p.Prime ∧ (p + d).Prime

private theorem common_of_short {n u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hne : u ≠ v) (hsame : u % 2 = v % 2) (h : ShortPath n u v) :
    CommonNeighbor n u v := by
  rcases h with h | h | ⟨a, ha, b, hb, hua, hab, hbv⟩
  · rcases h.eq_two_or_odd with h | h <;> omega
  · exact h
  · have ha1 := (Finset.mem_Icc.mp ha).1
    have hb1 := (Finset.mem_Icc.mp hb).1
    rcases hua.eq_two_or_odd with he | ho₁
    · have hu_eq : u = a := by omega
      exact ⟨b, hb, hu_eq.symm ▸ hab, hbv⟩
    rcases hab.eq_two_or_odd with he | ho₂
    · have hab_eq : a = b := by omega
      exact ⟨a, ha, hua, hab_eq.symm ▸ hbv⟩
    rcases hbv.eq_two_or_odd with he | ho₃
    · have hb_eq : b = v := by omega
      exact ⟨a, ha, hua, hb_eq ▸ hab⟩
    · omega

private theorem common_of_lt {n u v : ℕ} (h : PrimePairs n) (hu : 1 ≤ u)
    (hv : v ≤ n) (huv : u < v) (hsame : u % 2 = v % 2) : CommonNeighbor n u v := by
  have hd : Even (v - u) := ⟨(v - u) / 2, by omega⟩
  obtain ⟨p, hp₁, hp₂, hp, hpd⟩ := h u (v - u) hu (by omega) hd (by omega)
  refine ⟨p - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
  · rwa [show u + (p - u) = p by omega]
  · rwa [show p - u + v = p + (v - u) by omega]

private theorem common_of_pairs {n u v : ℕ} (h : PrimePairs n)
    (hu : u ∈ Finset.Icc 1 n) (hv : v ∈ Finset.Icc 1 n)
    (hne : u ≠ v) (hsame : u % 2 = v % 2) : CommonNeighbor n u v := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact common_of_lt h (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hv).2 huv hsame
  · obtain ⟨w, hw, hvw, hwu⟩ :=
      common_of_lt h (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hu).2 hvu hsame.symm
    exact ⟨w, hw, Nat.add_comm w u ▸ hwu, Nat.add_comm v w ▸ hvw⟩

private theorem opposite_neighbor {n v : ℕ} (hn : 4 ≤ n) (pairs : PrimePairs n)
    (hv : v ∈ Finset.Icc 1 n) :
    ∃ w ∈ Finset.Icc 1 n, v % 2 ≠ w % 2 ∧ (v + w).Prime := by
  by_cases hvone : v = 1
  · subst v
    exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by omega⟩, by decide, by decide⟩
  obtain ⟨hv₁, hv₂⟩ := Finset.mem_Icc.mp hv
  obtain ⟨z, hz, hne, hsame⟩ : ∃ z ∈ Finset.Icc 1 n, v ≠ z ∧ v % 2 = z % 2 := by
    by_cases hsmall : v ≤ 2
    · exact ⟨v + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨v - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  obtain ⟨w, hw, hp, _⟩ := common_of_pairs pairs hv hz hne hsame
  have hw₁ := (Finset.mem_Icc.mp hw).1
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  exact ⟨w, hw, by omega, hp⟩

theorem four_five_no_common (n : ℕ) : ¬ CommonNeighbor n 4 5 := by
  rintro ⟨w, _, hp, hq⟩
  rcases hp.eq_two_or_odd with hp | hp <;> rcases hq.eq_two_or_odd with hq | hq <;> omega

theorem diameter_three_iff_prime_pairs {n : ℕ} (hn : 10 ≤ n) :
    DiameterThree n ↔ PrimePairs n := by
  constructor
  · rintro ⟨paths, _⟩ u d hu hd ⟨k, hk⟩ hud
    obtain ⟨w, hw, hp, hpd⟩ := common_of_short hu (by omega : 1 ≤ u + d)
      (by omega) (by omega) (paths u (Finset.mem_Icc.mpr ⟨hu, by omega⟩)
        (u + d) (Finset.mem_Icc.mpr ⟨by omega, hud⟩) (by omega))
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_Icc.mp hw
    exact ⟨u + w, by omega, by omega, hp, (by simpa [Nat.add_left_comm, Nat.add_assoc,
      Nat.add_comm] using hpd)⟩
  · intro pairs
    constructor
    · intro u hu v hv hne
      by_cases hpar : u % 2 = v % 2
      · exact Or.inr (Or.inl (common_of_pairs pairs hu hv hne hpar))
      obtain ⟨w, hw, hwv, hvw⟩ := opposite_neighbor (by omega : 4 ≤ n) pairs hv
      by_cases huw : u = w
      · subst w
        exact Or.inl (Nat.add_comm v u ▸ hvw)
      obtain ⟨a, ha, hua, haw⟩ := common_of_pairs pairs hu hw huw (by omega)
      exact Or.inr (Or.inr ⟨a, ha, w, hw, hua, haw, Nat.add_comm v w ▸ hvw⟩)
    · exact ⟨4, Finset.mem_Icc.mpr ⟨by decide, by omega⟩,
        5, Finset.mem_Icc.mpr ⟨by decide, by omega⟩, by decide, by decide, four_five_no_common n⟩

/-- The all-sizes diameter claim forces prime pairs at each fixed positive even difference
in every window of the displayed size. In particular, taking the difference to be two
gives a twin prime pair beyond each prescribed lower bound. -/
theorem prime_pair_in_window (h : ∀ n, 10 ≤ n → DiameterThree n) (x d : ℕ)
    (hx : 1 ≤ x) (hd : 0 < d) (he : Even d) (hsize : 10 ≤ x + d) :
    ∃ p : ℕ, x < p ∧ p ≤ 2 * x + d ∧ p.Prime ∧ (p + d).Prime := by
  obtain ⟨p, h₁, h₂, h₃, h₄⟩ :=
    (diameter_three_iff_prime_pairs hsize).mp (h _ hsize) x d hx hd he le_rfl
  exact ⟨p, h₁, by omega, h₃, h₄⟩

theorem twin_primes_above (h : ∀ n, 10 ≤ n → DiameterThree n) (B : ℕ) :
    ∃ p > B, p.Prime ∧ (p + 2).Prime := by
  obtain ⟨p, hp, _, h₁, h₂⟩ :=
    prime_pair_in_window h (max B 8) 2 (by omega) (by decide) (by decide) (by omega)
  exact ⟨p, by omega, h₁, h₂⟩

end PrimeSumGraphDiameter
