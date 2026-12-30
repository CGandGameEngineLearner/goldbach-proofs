-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Lattices.HeckeHeights.LatticeHeightDescent
import Functoriality.SmallRank.Lattices.HeckeHeights.DedekindIndices
import Functoriality.SmallRank.Analysis.ExponentialPolynomials.ShiftEquations
import Functoriality.SmallRank.Analysis.ExponentialPolynomials.MellinStrips
import Functoriality.SmallRank.Lattices.HeckeHeights.GramDegree
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module

lemma recursion {X : Type} (h F : X → ℝ) {δ H₀ C B₀ : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) (hB : 0 ≤ B₀)
    (h0 : ∀ a, 0 ≤ h a) (base : ∀ a, h a ≤ H₀ → F a ≤ B₀)
    (step : ∀ a B, 0 ≤ B → H₀ < h a → (∀ a', h a' ≤ h a - δ → F a' ≤ B) → F a ≤ C * B) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ a, F a ≤ B * Real.exp (A * h a) := by
  have key : ∀ N : ℕ, ∀ a, h a ≤ H₀ + N * δ → F a ≤ B₀ * C ^ N := by
    intro N
    induction N with
    | zero => intro a ha; simpa using base a (by simpa using ha)
    | succ N ih =>
      intro a ha
      by_cases hle : h a ≤ H₀
      · exact (base a hle).trans (le_mul_of_one_le_right hB (one_le_pow₀ hC))
      · have := step a (B₀ * C ^ N) (by positivity) (not_le.mp hle) fun a' ha' =>
          ih a' (by push_cast at ha; linarith)
        rw [pow_succ]; linarith
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  refine ⟨Real.log C / δ, B₀ * Real.exp (Real.log C * (|H₀| / δ + 1)), by positivity,
    by positivity, fun a => ?_⟩
  have hx : 0 ≤ (h a + |H₀|) / δ := by have := h0 a; positivity
  have h1 := Nat.le_ceil ((h a + |H₀|) / δ)
  have h2 := (Nat.ceil_lt_add_one hx).le
  have h3 := key ⌈(h a + |H₀|) / δ⌉₊ a (by
    rw [div_le_iff₀ hδ] at h1
    have := neg_abs_le H₀
    linarith)
  refine h3.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [← Real.exp_log (by positivity : 0 < C ^ ⌈(h a + |H₀|) / δ⌉₊), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have e : Real.log C * (|H₀| / δ + 1) + Real.log C / δ * h a =
      ((h a + |H₀|) / δ + 1) * Real.log C := by ring
  rw [e]; exact mul_le_mul_of_nonneg_right h2 hlog

variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V]
variable {p : Ideal O} {q : ℕ}
variable {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] {ι : V →+ 𝔼}

lemma terms_card {M : Submodule O V} {N : ℕ} (hN : ri (p • M) M = N) (h0 : N ≠ 0) (m : ℕ) :
    (heckeTerms p q m M).Finite ∧ (heckeTerms p q m M).ncard ≤ 2 ^ N := by
  classical
  let Q := M.toAddSubgroup ⧸ (p • M).toAddSubgroup.addSubgroupOf M.toAddSubgroup
  have hQ : Nat.card Q = N := hN
  have : Finite Q := Nat.finite_of_card_ne_zero (hQ ▸ h0)
  let g : Submodule O V → Set Q := fun A =>
    {y | ∃ x : M.toAddSubgroup, (QuotientAddGroup.mk x : Q) = y ∧ (x : V) ∈ A}
  have hle : ∀ A ∈ heckeTerms p q m M, ∀ B ∈ heckeTerms p q m M, g A = g B → A ≤ B := by
    rintro A ⟨_, a2, _⟩ B ⟨b1, _, _⟩ hg x hx
    have : (QuotientAddGroup.mk ⟨x, a2 hx⟩ : Q) ∈ g B := hg ▸ ⟨⟨x, a2 hx⟩, rfl, hx⟩
    obtain ⟨y, hy, hyB⟩ := this
    have h1 : -(y : V) + x ∈ p • M := QuotientAddGroup.eq.mp hy
    simpa using add_mem hyB (b1 h1)
  have hinj : InjOn g (heckeTerms p q m M) := fun A hA B hB hg =>
    le_antisymm (hle A hA B hB hg) (hle B hB A hA hg.symm)
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  have h1 := Set.ncard_le_ncard_of_injOn (t := (univ : Set (Set Q))) g (fun _ _ => mem_univ _) hinj
  have : Fintype Q := Fintype.ofFinite Q
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card,
    hQ] at h1
  exact h1

lemma terms_top (ax : DegreeRankProperties (deg ι) p q) {M : Submodule O V} (hM : M.FG) :
    heckeTerms p q (finrank O M) M = {p • M} := by
  ext A
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩
  · have h4 := submoduleRelIndex_mul_relIndex h1 h2
    rw [show ri A M = _ from h3, ax.indexSmul M hM] at h4
    have : ri (p • M) A = 1 :=
      Nat.eq_of_mul_eq_mul_right (pow_pos (by have := ax.q1; omega) _) (h4.trans (one_mul _).symm)
    exact le_antisymm (relIndex_eq_one_iff_le.mp this) h1
  · rintro rfl; exact ⟨le_rfl, Submodule.smul_le_right, ax.indexSmul M hM⟩

lemma deg_le_polygon_of_isGreatest (ax : DegreeRankProperties (deg ι) p q) {n : ℕ} {Λ : Submodule O V} (fΛ : Λ.FG) (hn : finrank O Λ = n)
    (hg : ∀ j ≤ n, ∃ x, IsGreatest (degs ι Λ j) x) :
    ∀ E ≤ Λ, deg ι E ≤ Pol ι n Λ (finrank O E) := by
  intro E hE
  have hk : finrank O E ≤ n := hn ▸ ax.finrank_mono_of_fg _ _ fΛ hE
  obtain ⟨y, hy⟩ := hg _ hk
  refine le_trans ?_ (le_hull hk)
  rw [hy.csSup_eq]; exact hy.2 ⟨E, hE, rfl, rfl⟩

lemma concave_add_linear {n : ℕ} {P : ℕ → ℝ} (hP : IsConcaveSeq n P) (l : ℝ) : IsConcaveSeq n (fun k => P k + k * l) := by
  intro k hk
  have := hP k hk
  push_cast; linarith

lemma height_smul (ax : DegreeRankProperties (deg ι) p q) {n : ℕ} (hn0 : 0 < n) {Λ : Submodule O V} (fΛ : Λ.FG)
    (hn : finrank O Λ = n) (inv : ∀ E : Submodule O V, E.FG → ∃ E', E'.FG ∧ p • E' = E ∧
      ∀ M, p • M ≤ E → M ≤ E') (invmono : ∀ E E' : Submodule O V, p • E ≤ p • E' → E'.FG → E ≤ E')
    (hg : ∀ j ≤ n, ∃ x, IsGreatest (degs ι Λ j) x)
    (hg' : ∀ j ≤ n, ∃ x, IsGreatest (degs ι (p • Λ) j) x) :
    height ι n (p • Λ) = height ι n Λ := by
  have fp : (p • Λ).FG := ax.fgOfLe _ _ fΛ Submodule.smul_le_right
  have rp : finrank O ↥(p • Λ) = n := (ax.prk _ fΛ).trans hn
  have h1 := sSup_le_of ax fp (c := fun k => Pol ι n Λ k + k * (-Real.log q)) fun E hE => by
    obtain ⟨E', f', rfl, -⟩ := inv E (ax.fgOfLe _ _ fp hE)
    have := deg_le_polygon_of_isGreatest ax fΛ hn hg E' (invmono _ _ hE fΛ)
    rw [ax.degree_ideal_smul f', ax.prk _ f']; linarith
  have h2 := sSup_le_of ax fΛ (c := fun k => Pol ι n (p • Λ) k + k * Real.log q) fun E hE => by
    have f' := ax.fgOfLe _ _ fΛ hE
    have := deg_le_polygon_of_isGreatest ax fp rp hg' _ (smul_mono_right p hE)
    rw [ax.degree_ideal_smul f', ax.prk _ f'] at this; linarith
  rw [rp] at h1
  rw [hn] at h2
  have e : ∀ k ≤ n, Pol ι n (p • Λ) k = Pol ι n Λ k - k * Real.log q := fun k hk => by
    have a1 : Pol ι n (p • Λ) k ≤ _ := hull_le h1 (concave_add_linear concave_hull _) hk
    have a2 : Pol ι n Λ k ≤ _ := hull_le h2 (concave_add_linear concave_hull _) hk
    linarith
  unfold height
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [e k (Finset.mem_Ioo.mp hk).2.le, e n le_rfl]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  field_simp; ring

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module

variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V]
variable {p : Ideal O} {q : ℕ}
variable {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼]

lemma le_of_smul_le_smul {ι : V →+ 𝔼} (ax : DegreeRankProperties (deg ι) p q)
    (inv : ∀ E : Submodule O V, E.FG → ∃ E', E'.FG ∧ p • E' = E ∧ ∀ M, p • M ≤ E → M ≤ E')
    (E E' : Submodule O V) (h : p • E ≤ p • E') (f' : E'.FG) : E ≤ E' := by
  obtain ⟨N, fN, e, hN⟩ := inv (p • E') (ax.fgOfLe _ _ f' Submodule.smul_le_right)
  have r : finrank O E' = finrank O N := by rw [← ax.prk _ f', ← e, ax.prk _ fN]
  refine (hN E h).trans (ax.le_of_deg fN (hN E' le_rfl) r ?_)
  have h1 := ax.degree_ideal_smul fN
  have h2 := ax.degree_ideal_smul f'
  rw [e, ← r] at h1
  linarith

set_option maxHeartbeats 400000 in
theorem growth_of_ax [Nontrivial O] {n : ℕ} (hn : 0 < n) (hq : 1 < q)
    (inv : ∀ E : Submodule O V, E.FG → ∃ E', E'.FG ∧ p • E' = E ∧ ∀ M, p • M ≤ E → M ≤ E')
    {Ω : Type} (ι : Ω → V →+ 𝔼) (adm : Ω → Set (Submodule O V)) (f : Ω → Submodule O V → ℂ)
    (lam : ℕ → ℂ) (ax : ∀ omegaSym, DegreeRankProperties (deg (ι omegaSym)) p q)
    (h1 : ∀ omegaSym, ∀ Λ ∈ adm omegaSym, Λ.FG ∧ finrank O Λ = n ∧ ∀ j ≤ n, ∃ x, IsGreatest (degs (ι omegaSym) Λ j) x)
    (h2 : ∀ omegaSym (Λ Λ' : Submodule O V), Λ'.FG → p • Λ' ≤ Λ → Λ ≤ Λ' → (Λ ∈ adm omegaSym ↔ Λ' ∈ adm omegaSym))
    (h3 : ∀ omegaSym, ∀ Λ' ∈ adm omegaSym, ∀ m ≤ n, lam m * f omegaSym Λ' = ∑ᶠ Λ'' ∈ heckeTerms p q m Λ', f omegaSym Λ'')
    (h4 : ∀ H D : ℝ, ∃ B : ℝ, ∀ omegaSym, ∀ Λ ∈ adm omegaSym, height (ι omegaSym) n Λ ≤ H → |deg (ι omegaSym) Λ| ≤ D →
      ‖f omegaSym Λ‖ ≤ B) :
    ∃ A B : ℝ, ∀ omegaSym, ∀ Λ ∈ adm omegaSym,
      ‖f omegaSym Λ‖ ≤ B * Real.exp (A * (height (ι omegaSym) n Λ + |deg (ι omegaSym) Λ|)) := by
  classical
  have lat := fun omegaSym Λ (hΛ : Λ ∈ adm omegaSym) =>
    lattice_of_ax (ax omegaSym) n Λ (h1 omegaSym Λ hΛ).1 (h1 omegaSym Λ hΛ).2.1 (h1 omegaSym Λ hΛ).2.2
  obtain ⟨l, hl⟩ : ∃ l, Real.log q = l := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ Real.log_pos (by exact_mod_cast hq)
  simp only [hl] at lat
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have down : ∀ omegaSym, ∀ Λ ∈ adm omegaSym, p • Λ ∈ adm omegaSym ∧ f omegaSym (p • Λ) = lam n * f omegaSym Λ ∧
      deg (ι omegaSym) (p • Λ) = deg (ι omegaSym) Λ - n * l ∧ height (ι omegaSym) n (p • Λ) = height (ι omegaSym) n Λ := by
    intro omegaSym Λ hΛ
    obtain ⟨a1, a2, a3⟩ := h1 omegaSym Λ hΛ
    have hp := (h2 omegaSym _ Λ a1 le_rfl Submodule.smul_le_right).mpr hΛ
    refine ⟨hp, ?_, by rw [(ax omegaSym).degree_ideal_smul a1, a2, hl],
      height_smul (ax omegaSym) hn a1 a2 inv (le_of_smul_le_smul (ax omegaSym) inv) a3 (h1 omegaSym _ hp).2.2⟩
    rw [h3 omegaSym Λ hΛ n le_rfl, ← a2, terms_top (ax omegaSym) a1, finsum_mem_singleton]
  have up : ∀ omegaSym, ∀ Λ ∈ adm omegaSym, ∃ Λ' ∈ adm omegaSym, p • Λ' = Λ := by
    intro omegaSym Λ hΛ
    obtain ⟨E', f', e, -⟩ := inv Λ (h1 omegaSym Λ hΛ).1
    exact ⟨E', (h2 omegaSym Λ E' f' e.le (e ▸ Submodule.smul_le_right)).mp hΛ, e⟩
  by_cases hμ : lam n = 0
  · refine ⟨0, 0, fun omegaSym Λ hΛ => ?_⟩
    obtain ⟨Λ', h', rfl⟩ := up omegaSym Λ hΛ
    rw [(down omegaSym Λ' h').2.1, hμ]; simp
  obtain ⟨β, hβ⟩ : ∃ β, β = -Real.log ‖lam n‖ / (n * l) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Ω → Submodule O V → ℝ,
      ∀ omegaSym Λ, F omegaSym Λ = ‖f omegaSym Λ‖ * Real.exp (-β * deg (ι omegaSym) Λ) := ⟨_, fun _ _ => rfl⟩
  have Fdown : ∀ omegaSym, ∀ Λ ∈ adm omegaSym, F omegaSym (p • Λ) = F omegaSym Λ := by
    intro omegaSym Λ hΛ
    obtain ⟨-, a2, a3, -⟩ := down omegaSym Λ hΛ
    simp only [hF]
    have e : -β * (deg (ι omegaSym) Λ - n * l) = -Real.log ‖lam n‖ + -β * deg (ι omegaSym) Λ := by
      rw [hβ]; field_simp; ring
    rw [a2, a3, e, Real.exp_add, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hμ), norm_mul]
    have := (norm_pos_iff.mpr hμ).ne'
    field_simp
  have shift : ∀ N : ℕ, ∀ omegaSym, ∀ Λ ∈ adm omegaSym, |deg (ι omegaSym) Λ| ≤ (N + 1) * (n * l) →
      ∃ Λ₀ ∈ adm omegaSym, height (ι omegaSym) n Λ₀ = height (ι omegaSym) n Λ ∧ F omegaSym Λ₀ = F omegaSym Λ ∧
        |deg (ι omegaSym) Λ₀| ≤ n * l := by
    intro N
    induction N with
    | zero => intro omegaSym Λ hΛ h; exact ⟨Λ, hΛ, rfl, rfl, by simpa using h⟩
    | succ N ih =>
      intro omegaSym Λ hΛ h
      push_cast at h
      have hN : (0 : ℝ) ≤ N * (n * l) := by positivity
      have hnl : (0 : ℝ) < n * l := by positivity
      rw [abs_le] at h
      rcases le_total 0 (deg (ι omegaSym) Λ) with hs | hs
      · obtain ⟨a1, -, a3, a4⟩ := down omegaSym Λ hΛ
        obtain ⟨Λ₀, b1, b2, b3, b4⟩ := ih omegaSym _ a1 (by rw [a3, abs_le]; constructor <;> nlinarith)
        exact ⟨Λ₀, b1, b2.trans a4, b3.trans (Fdown omegaSym Λ hΛ), b4⟩
      · obtain ⟨Λ', h', rfl⟩ := up omegaSym Λ hΛ
        obtain ⟨a1, -, a3, a4⟩ := down omegaSym Λ' h'
        rw [a3] at h hs
        obtain ⟨Λ₀, b1, b2, b3, b4⟩ := ih omegaSym _ h' (by rw [abs_le]; constructor <;> nlinarith)
        exact ⟨Λ₀, b1, b2.trans a4.symm, b3.trans (Fdown omegaSym Λ' h').symm, b4⟩
  obtain ⟨B₀, hB₀⟩ := h4 (2 * n ^ 3 * (n + 1) * l) (n * l)
  obtain ⟨w, hwd⟩ : ∃ w : ℕ → ℝ, ∀ m, w m = ‖lam m‖ * Real.exp (β * (m * l)) :=
    ⟨_, fun _ => rfl⟩
  have hw : ∀ m, 0 ≤ w m := fun m => by rw [hwd]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 2 ^ q ^ n = R := ⟨_, rfl⟩
  have hsum : 0 ≤ ∑ m ∈ Finset.range (n + 1), w m := Finset.sum_nonneg fun m _ => hw m
  have unF : ∀ omegaSym Λ (B : ℝ), F omegaSym Λ ≤ B ↔ ‖f omegaSym Λ‖ ≤ B * Real.exp (β * deg (ι omegaSym) Λ) := by
    intro omegaSym Λ B
    simp only [hF]
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have base : ∀ omegaSym, ∀ Λ ∈ adm omegaSym, height (ι omegaSym) n Λ ≤ 2 * n ^ 3 * (n + 1) * l →
      F omegaSym Λ ≤ |B₀| * Real.exp (|β| * (n * l)) := by
      intro omegaSym Λ hΛ hh
      obtain ⟨N, hN⟩ := exists_nat_ge (|deg (ι omegaSym) Λ| / (n * l))
      rw [div_le_iff₀ (by positivity)] at hN
      obtain ⟨Λ₀, b1, b2, b3, b4⟩ := shift N omegaSym Λ hΛ (by nlinarith [mul_pos hnR hl0])
      rw [← b3, hF]
      refine mul_le_mul ((hB₀ omegaSym Λ₀ b1 (b2 ▸ hh) b4).trans (le_abs_self _))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left b4 (abs_nonneg _)
  have step : ∀ omegaSym, ∀ Λ ∈ adm omegaSym, ∀ B : ℝ, 0 ≤ B → 2 * n ^ 3 * (n + 1) * l < height (ι omegaSym) n Λ →
      (∀ M ∈ adm omegaSym, height (ι omegaSym) n M ≤ height (ι omegaSym) n Λ - l / n → F omegaSym M ≤ B) →
      F omegaSym Λ ≤ (∑ m ∈ Finset.range (n + 1), w m + R) * B := by
      intro omegaSym Λ hΛ B hB hh hyp
      obtain ⟨j, Λ', j0, jn, f', hmem, hd, hh', jumpPattern_of_ne⟩ := (lat omegaSym Λ hΛ).2.2 hh
      have h' : Λ' ∈ adm omegaSym := (h2 omegaSym Λ Λ' f' hmem.1 hmem.2.1).mp hΛ
      obtain ⟨fin, card⟩ := terms_card (q := q) (N := q ^ n) (M := Λ') (p := p)
        (by rw [(ax omegaSym).indexSmul _ f', (h1 omegaSym Λ' h').2.1]) (by positivity) (n - j)
      have rel := h3 omegaSym Λ' h' (n - j) (by omega)
      rw [finsum_mem_eq_finite_toFinset_sum _ fin,
        ← Finset.add_sum_erase _ _ (fin.mem_toFinset.mpr hmem)] at rel
      have b1 := (unF omegaSym Λ' B).mp (hyp Λ' h' hh')
      have b2 : ∑ M ∈ fin.toFinset.erase Λ, ‖f omegaSym M‖ ≤
          (fin.toFinset.erase Λ).card • (B * Real.exp (β * deg (ι omegaSym) Λ)) :=
        Finset.sum_le_card_nsmul _ _ _ fun M hM => by
          obtain ⟨c1, c2⟩ := Finset.mem_erase.mp hM
          have c3 := fin.mem_toFinset.mp c2
          obtain ⟨d1, d2⟩ := jumpPattern_of_ne M c3 c1
          rw [← d1]
          refine (unF omegaSym M B).mp (hyp M ((h2 omegaSym M Λ' f' c3.1 c3.2.1).mpr h') ?_)
          have : l / n ≤ l := div_le_self hl0.le (by exact_mod_cast hn)
          linarith
      have b3 : (((fin.toFinset.erase Λ).card : ℕ) : ℝ) ≤ R := by
        rw [Set.ncard_eq_toFinset_card _ fin, hR] at card
        exact_mod_cast Finset.card_erase_le.trans card
      have b4 : w (n - j) ≤ ∑ m ∈ Finset.range (n + 1), w m :=
        Finset.single_le_sum (fun m _ => hw m) (Finset.mem_range.mpr (by omega))
      have hE : 0 ≤ B * Real.exp (β * deg (ι omegaSym) Λ) := by positivity
      have b5 : ‖lam (n - j) * f omegaSym Λ'‖ ≤ w (n - j) * (B * Real.exp (β * deg (ι omegaSym) Λ)) := by
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left b1 (norm_nonneg _)).trans (le_of_eq ?_)
        simp only [hwd]
        rw [hd, mul_add, Real.exp_add, Nat.cast_sub jn.le]; ring
      rw [unF, eq_sub_of_add_eq rel.symm]
      refine (norm_sub_le _ _).trans ?_
      have b6 := (norm_sum_le _ _).trans b2
      rw [nsmul_eq_mul] at b6
      nlinarith [mul_le_mul_of_nonneg_right b3 hE, mul_le_mul_of_nonneg_right b4 hE]
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (hR ▸ Nat.one_le_two_pow : 1 ≤ R)
  obtain ⟨A, B, hA, hB, hAB⟩ := recursion (X := Σ omegaSym, adm omegaSym) (fun a => height (ι a.1) n a.2.1)
    (fun a => F a.1 a.2.1) (δ := l / n) (H₀ := 2 * n ^ 3 * (n + 1) * l)
    (C := ∑ m ∈ Finset.range (n + 1), w m + R) (B₀ := |B₀| * Real.exp (|β| * (n * l)))
    (div_pos hl0 hnR) (le_add_of_nonneg_of_le hsum hR1)
    (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (fun a => (lat a.1 a.2.1 a.2.2).1)
    (fun a ha => base a.1 a.2.1 a.2.2 ha)
    (fun a B hB ha hyp => step a.1 a.2.1 a.2.2 B hB ha fun M hM h => hyp ⟨a.1, M, hM⟩ h)
  refine ⟨A + |β|, B, fun omegaSym Λ hΛ => ?_⟩
  refine ((unF omegaSym Λ _).mp (hAB ⟨omegaSym, Λ, hΛ⟩)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  have c1 := (lat omegaSym Λ hΛ).1
  have c2 : β * deg (ι omegaSym) Λ ≤ |β| * |deg (ι omegaSym) Λ| := by rw [← abs_mul]; exact le_abs_self _
  simp only
  nlinarith [mul_nonneg hA (abs_nonneg (deg (ι omegaSym) Λ)), mul_nonneg (abs_nonneg β) c1]

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module

lemma ax_deg {O : Type} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    {V : Type} [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] {ι : V →+ 𝔼} (hι : IsMetric ι)
    {p : Ideal O} (hm : p.IsMaximal) (hp : p ≠ ⊥) :
    DegreeRankProperties (deg (O := O) ι) p (Ideal.absNorm p) := by
  have : Module.IsTorsionFree O V := Module.IsTorsionFree.trans_faithfulSMul O K V
  exact
    { q1 := alg_q1 hm hp
      idx := deg_idx K hι
      sub := deg_sub K hι
      bot := deg_bot hι
      indexSmul := fun _ h => relIndex_smul_eq_absNorm_pow hm h
      prk := fun _ h => finrank_ideal_smul_of_fg hp h
      gap := fun _ _ h1 h2 h3 => alg_gap hm hp h1 h2 h3
      finrank_modular := fun _ _ h1 h2 => alg_finrank_modular h1 h2
      finrank_mono_of_fg := fun _ _ h1 h2 => alg_finrank_mono_of_fg h1 h2
      rk0 := fun _ h1 h2 => eq_bot_of_fg_of_finrank_eq_zero h1 h2
      fgOfLe := fun _ _ h1 h2 => fg_of_le_of_fg h1 h2
      existsLeFinrankEq := fun _ h => exists_le_finrank_eq h
      ext := fun _ _ h1 h2 h3 => alg_ext K hp h1 h2 h3 }

theorem lemma52lattice : SlopeDropLatticeInequalities := by
  intro O _ _ _ _ K _ _ _ V _ _ _ _ 𝔼 _ _ ι hι n p hm hp Λ fΛ hn hg
  exact lattice_of_ax (ax_deg K hι hm hp) n Λ fΛ hn hg

theorem lemma52growth : HeckeHeightGrowth := by
  intro O _ _ _ _ K _ _ _ V _ _ _ _ 𝔼 _ _ n p hn hm hp Ω ι adm f lam hι h1 h2 h3 h4
  have : Module.IsTorsionFree O V := Module.IsTorsionFree.trans_faithfulSMul O K V
  exact growth_of_ax hn (alg_q1 hm hp)
    (fun E hE => ⟨idealInverseSubmodule p E, fg_idealInv_submodule hp hE, smul_idealInv_submodule K hp E,
      fun M h x hx y hy => h (Submodule.smul_mem_smul hy hx)⟩)
    ι adm f lam (fun omegaSym => ax_deg K (hι omegaSym) hm hp) h1 h2 h3 h4

theorem main53 : ExponentialPolynomialOfTwoRecurrences := lemma53
theorem mainMellin : MellinStep := mellinStep
theorem main58c : MellinHolomorphyFromBounds := lemma58c
theorem main58d : MellinFactorVanishing := lemma58d
theorem vanishingAtShiftedPoint_holds : VanishingAtShiftedPoint := vanishingAtShiftedPoint_holds₂

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
