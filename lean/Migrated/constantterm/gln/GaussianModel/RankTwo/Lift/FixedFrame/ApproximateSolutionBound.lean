import GaussianModel.RankTwo.Lift.FixedFrame.Basic
import GaussianModel.RankTwo.Lift.Basic.Layers
import GaussianModel.RankTwo.Lift.Basic.MatrixSolutions
import GaussianModel.RankTwo.Lift.BoundedHeight.ScalarCancellation

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N M B Q U : Amb K P} {X Γ : K.Mod Unit} {G Z : K.Sub Unit}
  {S S' T R : Set Site} {i : Bool} {θ Θ c e Λ : ℝ} {d : K.Mod Unit → K.Mod Unit}

@[simps] def Amb.modulo (B : Amb K P) (S : Set Site) (Z : K.Sub Unit) : Amb K P :=
  { B with sites := S, kernel := fun z => B.kernel z ⊔ Z, rank := B.rank * (1 - rk Z) }

theorem IsDown.len_of_disjoint (h : IsDown Z T R d) (t : G ⊓ Z = ⊥) (x : X ≤ sub G) (J) (w : X ≲ J * lat G) (l : Lies Rᶜ X) (g : On Rᶜ G := by sites)
    (o : Lies (T ∪ R)ᶜ J := by sites) (a : Apart J (lat G) := by sites) : len X (J * lat G) = (1 - rk Z) * len (d X) (J * d (lat G)) := by
  have i : J * lat G ≤ sub G := by rw [mul_lat]; exact inf_le_right
  rw [← h.mul J (lat G), h.len_eq X (J * lat G), mul_div_cancel₀ _ h.pos.ne', ← len_inf_of_le (Z := _ ⊔ _) x, sup_inf_assoc_of_le _ i, ← Hom.map_inf,
    inf_comm, t]
  simp

theorem IsDown.share_modulo (h : IsDown Z T R d) (b : B.Valid) (x : X ≤ B.source) (l : Lies Rᶜ X) (db : Disjoint B.sites (T ∪ R)) (S v) :
    B.share v θ (d X) = (B.modulo S Z).share v θ X := by
  have e (z) : B.val θ (d X) z = (1 - rk Z)⁻¹ * (B.modulo S Z).val θ X z := by
    rw [Amb.val, h.len_off X (twist θ B.source ⊔ sub (B.kernel z)) (y := Lies.compl (Class.sup _ (lies_twist.2 b.lies) (lies_sub.2 (b.kernel_on z))) db.symm)]
    simp [Amb.val, sup_assoc, div_eq_inv_mul]
  simp only [Amb.share_eq, e, v.const_mul, Amb.modulo_rank]
  field_simp

theorem IsDown.rk_of_disjoint (h : IsDown Z T R d) (t : G ⊓ Z = ⊥) (g : On Rᶜ G := by sites) : rk G = (1 - rk Z) * rk (span (d (lat G))) := by
  rw [h.rk_eq (lat G) (by simp), mul_div_cancel₀ _ h.pos.ne']; simp [excess_eq_rank_sub_rank_inf₂, t]

namespace Kit.Data

def Splits (𝒦 : Kit.Data K P) (N : Amb K P) (i : Bool) (c : ℝ) : Prop :=
  ∃ M F, 𝒦.Late M ∧ 𝒦.Plain F ∧ F.gen = 0 ∧ M.deg i = c ∧ F.deg (!i) = 0 ∧ Disjoint M.sites F.sites ∧ M * F = N

theorem Splits.late (h : 𝒦.Splits N i c) : 𝒦.Late N := by obtain ⟨M, F, _, _, _, _, _, _, rfl⟩ := h; amb

theorem Splits.le_deg (h : 𝒦.Splits N i c) : c ≤ N.deg i := by obtain ⟨M, F, _, _, _, _, _, _, rfl⟩ := h; degs

theorem Splits.mul (h : 𝒦.Splits N i c) (m : 𝒦.Plain M) (g : M.gen = 0) (d : Disjoint N.sites M.sites) : 𝒦.Splits (N * M) i c := by
  obtain ⟨N, F, _, _, _, _, _, _, rfl⟩ := h
  obtain ⟨M, G, _, ⟨_, _, -, _⟩, _, _, rfl⟩ := m.exists_split i
  exact ⟨N * M, F * G, by amb, by amb, by degs, by degs, by degs, by sites, by ac_rfl⟩

structure Suits (𝒦 : Kit.Data K P) (Θ : ℝ) (N : Amb K P) : Prop where
  splits (i : Bool) : 𝒦.Splits N i 1
  gen : N.gen ∈ Icc 3 4
  size : N.size ≤ Θ

theorem Suits.mul {Θ'} (h : 𝒦.Suits Θ' N) (m : 𝒦.Plain M) (g : M.gen = 0) (l : Θ' + M.size ≤ Θ) (d : Disjoint N.sites M.sites := by sites) :
    𝒦.Suits Θ (N * M) := ⟨fun i => (h.1 i).mul m g d, by degs [h.2], by degs [h.3]⟩

def HasExpectedMultiplicities (𝒦 : Kit.Data K P) (Θ e : ℝ) (B Q : Amb K P) (R : Set Site) : Prop := ∀ ⦃N θ X⦄, 𝒦.Suits Θ N → Disjoint N.sites (Q.sites ∪ R) → θ ∈ Icc 0 Θ →
  X ≤ (N * Q).source → Lies Rᶜ X →
    𝒦.dim (N * Q) θ X ≤ ∑ i, (N.deg i - 1) * N.deg (!i) * (N * Q).share (𝒦.page i) θ X + N.tot * (N * B).share 𝒦.w θ X + e

theorem Twisted.hasExpectedMultiplicities_const {ν C} (h : 𝒦.Twisted ν C B S Γ) (m : (Amb.const S Γ).IsMatrix B ν.n) (b : 𝒦.Plain B) (g : B.gen ≤ 2)
    (s : B.size + ν.Θ ≤ 𝒦.H) : 𝒦.HasExpectedMultiplicities ν.Θ (2 * ν.Θ⁻¹ + 𝒦.H ^ C * 𝒦.η) B (.const S Γ) ∅ := by
  rintro N θ X ⟨n, n₁, n₂⟩ d t x -
  have l := (n true).late
  have p := m.pos
  obtain ⟨q, vb, sb, le, r⟩ := m; have dq := d.mono_right subset_union_left; have db := dq.mono_right sb; have vq := l.valid.mul q.1 dq
  have k (i) : N.deg i ∈ Icc 1 ν.Θ := ⟨(n i).le_deg, (l.valid.deg_le_tot i).trans (by degs)⟩
  have f : 𝒦.Frame (N * B) := (l.mul b (by degs) db).frame (by rw [Amb.mul_size]; linarith)
  have y : X ≤ (N * B).source := x.trans (mul_le_mul_of_apart le_rfl le (Lies.apart l.valid.lies q.1.lies dq) (Lies.apart l.valid.lies vb.lies db) (Lies.apart l.valid.lies vb.lies db))
  have h₁ := h.equations l n₁ dq k (by degs) t x
  have h₂ := h.solutions l n₁ dq k (by degs) t n (inf_le_left.trans x : X ⊓ 𝒦.zero (N * B) θ ≤ _)
  rw [𝒦.dim_def, 𝒦.length_eq_const N B (.const S Γ) _ _ r, mul_le_mul_iff_right₀ p] at h₁
  have h₃ := 𝒦.length_le_add_inf (N * .const S Γ) X (𝒦.zero (N * B) θ) (𝒦.zero (N * .const S Γ) θ) vq
  have h₄ : ∑ i, N.deg (!i) * (N * B).share (𝒦.page i) θ X ≤ N.tot * (N * B).share 𝒦.w θ X := by
    rw [← 𝒦.share_page_add_share_page_not true, Fintype.sum_bool, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (l.valid.deg_le_tot _) (Amb.share_nonneg ..))
      (mul_le_mul_of_nonneg_right (l.valid.deg_le_tot _) (Amb.share_nonneg ..))
  have h₅ (i) := mul_le_mul_of_nonneg_left ((N * .const S Γ).share_le_share (𝒦.page i) θ (inf_le_left (a := X) (b := 𝒦.zero (N * B) θ)) vq x)
    (mul_nonneg (sub_nonneg.2 (k i).1) (l.valid.deg_nonneg !i))
  have := 𝒦.H_pos
  grw [(N * B).share_le_share 𝒦.w θ (inf_le_right (a := X) (b := 𝒦.zero (N * B) θ)), f.share_zero θ, Finset.sum_le_sum fun i _ => h₅ i] at h₂
  simp only [← 𝒦.dim_def] at h₃
  linarith

namespace HasExpectedMultiplicities
variable (h : 𝒦.HasExpectedMultiplicities Θ e B Q R)
include h

theorem mono {e'} (l : e ≤ e') : 𝒦.HasExpectedMultiplicities Θ e' B Q R := fun _ _ _ a b c x y => (h a b c x y).trans (by gcongr)

theorem mul (u : U.IsConst) (d : Disjoint U.sites (Q.sites ∪ R)) : 𝒦.HasExpectedMultiplicities Θ e (B * U) (Q * U) R := fun N θ X n a t x o => by
  have du : Disjoint N.sites U.sites := a.mono_right (subset_union_right.trans subset_union_left); have dn : Disjoint N.sites (Q.sites ∪ R) := a.mono_right (union_subset_union subset_union_left (Subset.refl _)); simpa only [mul_right_comm N U, ← mul_assoc N, Amb.mul_deg, Amb.mul_tot, u.deg, u.tot, add_zero] using
    h (n.mul (M := U) (by amb) (by degs) (by degs) du) (dn.union_left d) t (X := X) (by rwa [mul_assoc, mul_comm U]) o

end HasExpectedMultiplicities

theorem Frame.dim_const (n : 𝒦.Frame N) (q : Q.IsConst) (d : Disjoint N.sites Q.sites) (t : θ ∈ Icc 0 𝒦.H) (x : X ≤ (N * Q).source) :
    X ≲ 𝒦.zero N θ * Q.source ∧ |𝒦.dim (N * Q) θ X - 𝒦.length (N * Q) X (𝒦.zero N θ * Q.source)| ≤ 3 * (𝒦.H ^ 2 * 𝒦.η) := by
  have f := n.mul_const q d; have a₁ := Lies.apart n.valid.lies q.1.lies d; have a₂ := Lies.apart (n.lies_zero θ) q.1.lies d
  have w : (N * Q).source ≲ 𝒦.zero N θ * Q.source := Within.mul (within_zero le_rfl) Within.rfl a₁ a₁ a₂
  have i : 𝒦.zero N θ * Q.source ≤ (N * Q).source := mul_le_mul_of_apart (zero_le t.1) le_rfl a₂ a₂ a₁
  have z : 𝒦.zero (N * Q) θ ≤ (N * Q).source := by amb
  have a := (n.price_lengthLeMulShare_of_mem_Icc θ).length_mul_small (f.price_lengthLeMulShare_of_mem_Icc θ) Q.source (o := Lies.compl q.1.lies d)
  have b := 𝒦.length_mul_const N Q N.source (𝒦.zero N θ) (a := a₁) (a' := a₂)
  have c := 𝒦.length_sup_eq (N * Q) (N * Q).source (𝒦.zero (N * Q) θ) (𝒦.zero N θ * Q.source)
  have k := 𝒦.length_le_add (N * Q) (N * Q).source (𝒦.zero N θ * Q.source) (𝒦.zero (N * Q) θ)
  rw [sup_eq_left.2 z, sup_comm] at c
  have h₁ := 𝒦.le_dim f t
  have h₂ := 𝒦.dim_le N θ N.source
  rw [← Amb.mul_source] at b
  rw [q.mul_vol] at h₁
  simp only [𝒦.dim_def] at *
  refine ⟨by within, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [𝒦.length_triangle (N * Q) X (𝒦.zero (N * Q) θ) (𝒦.zero N θ * Q.source), 𝒦.η_le 2]
  · linarith [𝒦.length_triangle (N * Q) X (𝒦.zero N θ * Q.source) (𝒦.zero (N * Q) θ), 𝒦.η_le 2, 𝒦.η_pos]

theorem HasExpectedMultiplicities.of_down (h : 𝒦.HasExpectedMultiplicities Θ e B (.const S (d (lat G))) ∅) (k : IsDown Z T R d) (t : G ⊓ Z = ⊥) (p : 0 < rk G) (b : B.Valid)
    (i : lat G ≤ B.source) (c : S.Countable) (o : On (S \ R) G) (sb : B.sites ∪ (T ∪ R) ⊆ S) (db : Disjoint B.sites (T ∪ R)) (l : Θ ≤ 𝒦.H) :
    𝒦.HasExpectedMultiplicities Θ (e + 6 * (𝒦.H ^ 2 * 𝒦.η)) (B.modulo (S \ R) Z) (.const (S \ R) (lat G)) R := by
  intro N θ X n a m x y; have dn : Disjoint N.sites S := a.mono_right (show S ⊆ (S \ R) ∪ R from fun u h => (Classical.em (u ∈ R)).elim Or.inr fun v => Or.inl ⟨h,v⟩)
  have z := k.pos; have dt := dn.mono_right (subset_union_right.trans sb); have dbn := dn.mono_right (subset_union_left.trans sb); have og := On.mono o sdiff_subset; have gr : On Rᶜ G := On.mono o fun _ h => h.2
  have r : rk (span (lat G)) = (1 - rk Z) * rk (span (d (lat G))) := by rw [span_lat, k.rk_of_disjoint t]
  have q := Amb.isConst_const (P := P) (c.mono (sdiff_subset (t := R))) (Γ := lat G) (by sites) (by simp) (by simpa)
  have j : d (lat G) ≤ B.source := k.le_off i (Lies.compl b.lies db.symm)
  have q' := Amb.isConst_const (P := P) c (k.lies_of (X := lat G) (by sites) (by sites)) (j.trans b.integral) (by rw [span_lat] at r; nlinarith)
  have f : 𝒦.Frame N := (n.1 true).late.frame (n.3.trans l); have fn := f.valid.lies; have rn := Lies.apart fn (lies_lat.2 og) dn
  have x' : d X ≤ (N * .const S (d (lat G))).source := (k.mono x).trans (k.mul N.source (lat G) (Lies.compl fn dt.symm) rn).le
  have g : X ≤ sub G := x.trans (by rw [Amb.mul_source, Amb.const_source, mul_lat (Lies.apart fn (lies_sub.2 og) dn)]; exact inf_le_right)
  obtain ⟨w, h₁⟩ := f.dim_const q (a.mono_right subset_union_left) ⟨m.1, m.2.trans l⟩ x
  obtain ⟨-, h₂⟩ := f.dim_const q' dn ⟨m.1, m.2.trans l⟩ x'
  have h₃ : 𝒦.length (N * .const (S \ R) (lat G)) X (𝒦.zero N θ * lat G) = 𝒦.length (N * .const S (d (lat G))) (d X) (𝒦.zero N θ * d (lat G)) := by
    simp only [length, k.len_of_disjoint t g (𝒦.zero N θ) w y gr (Lies.compl (f.lies_zero θ) dt.symm) (Lies.apart (f.lies_zero θ) (lies_lat.2 og) dn), Amb.mul_gen, Amb.const_gen, Amb.mul_rank, Amb.const_rank, r]
    field_simp
  have h₄ (v) : (N * .const S (d (lat G))).share v θ (d X) = (N * .const (S \ R) (lat G)).share v θ X := by
    have e {X Γ S} (x : X ≤ (N * .const S Γ).source) (_ : Lies N.sitesᶜ Γ) (z) :
        (N * .const S Γ).val θ X z = len X ((twist θ N.source ⊔ sub (N.kernel z)) * Γ) := by
      have i : N.source * Γ ≤ sub (span Γ) := smul_le_span N.source Γ
      have i' : twist θ (N.source * Γ) ≤ sub (span Γ) := by simpa using (twist θ).mono i
      rw [sup_mul_eq, Amb.val, ← len_inf_of_le (x.trans i)]
      simp [sup_inf_assoc_of_le _ i']
    have e' (z) : (N * .const (S \ R) (lat G)).val θ X z = (1 - rk Z) * (N * .const S (d (lat G))).val θ (d X) z := by
      rw [e x (Lies.compl (lies_lat.2 og) dn), e x' (Lies.compl q'.1.lies dn)]
      have iz : Lies N.sites (twist θ N.source ⊔ sub (N.kernel z)) := Class.sup _ (lies_twist.2 fn) (lies_sub.2 (f.valid.kernel_on z)); have az := Lies.apart iz (lies_lat.2 og) dn; exact k.len_of_disjoint t g (twist θ N.source ⊔ sub (N.kernel z)) ((Within.of_le x).trans (Within.mul (I := N.source) (J := lat G) (by within) Within.rfl rn rn az)) y gr (Lies.compl iz dt.symm) az
    simp only [Amb.share_eq, e', v.const_mul, Amb.mul_rank, Amb.const_rank, r]
    field_simp
  have h₅ : (N * B).share 𝒦.w θ (d X) = (N * B.modulo (S \ R) Z).share 𝒦.w θ X := by
    rw [k.share_modulo (f.valid.mul b dbn) (x.trans (mul_le_mul_of_apart le_rfl i rn (Lies.apart fn b.lies dbn) (Lies.apart fn b.lies dbn))) y (dt.union_left db) S]
    simp [Amb.share_eq, Amb.val, sup_assoc, mul_assoc]
  have h₀ := h n (dn.union_right (by simp)) m x' (by sites)
  simp only [h₄, h₅, Amb.const_source] at h₀ h₁ h₂
  linarith [abs_le.1 h₁, abs_le.1 h₂]

theorem Separator.hull_le {D E} (s : 𝒦.Separator θ D E) (n : N.Valid) (f : 𝒦.Frame (N * D)) (t : θ ∈ Icc 0 𝒦.H) (x : X ≤ N.source) (c : S.Countable)
    (o : Lies S X) (ns : N.sites ⊆ S) (sd : Disjoint S D.sites) (l : 0 ≤ Λ) :
    (𝒦.page i).lenHull Λ X (vanish N.source N.kernel fun _ => θ) / N.rank ≤ 𝒦.unit N.gen * 𝒦.dim (N * D) θ (X * E i) + 3 * Λ * 𝒦.η := by
  have v := s.plain.valid
  have h₁ := s.le
  have h₂ := s.lies i; have nd := sd.mono_left ns; have ne := Lies.apart n.lies h₂ nd; have nn := Lies.apart n.lies v.lies nd
  have h₃ := (h₁ i).trans v.integral
  have _ := n.rank_pos
  have _ := v.rank_pos
  have a : D.deficit (𝒦.page i) θ (E i) ≤ 2 * 𝒦.η := by
    have a := (𝒦.deficit_part_le i D θ (E true ⊔ E false)).trans (s.deficit_le θ)
    have b := D.share_sup_le (𝒦.page i) θ (E true) (E false)
    have c := s.share !i
    rw [Amb.deficit_def] at *
    cases i <;> simp only [Bool.not_true, Bool.not_false] at c <;> linarith
  have y : X * E i ≤ (N * D).source := mul_le_mul_of_apart x (h₁ i) (Lies.apart o h₂ sd) (Lies.apart o v.lies sd) nn
  have k := (𝒦.page i).mul_lenHull_le_of_lenShare (Z := E i) (M := X) (B := vanish N.source N.kernel fun _ => θ) (y := D.rank)
    (C := vanish (N * D).source (N * D).kernel fun _ => θ) (ε := 2 * 𝒦.η * (N.rank * D.rank)) c Λ (fun z => by
      rw [← mul_eq_smul, mul_comm, vanish_apply, sup_mul_eq (Lies.apart (lies_twist.2 n.lies) h₂ nd) (Lies.apart (lies_sub.2 (n.kernel_on z)) h₂ nd), twist_mul, sub_mul_eq]
      exact sup_le_sup ((twist θ).mono (mul_le_mul_of_apart le_rfl (h₁ i) ne nn nn)) (sub.mono (inf_le_left.trans le_sup_left)))
    (fun J j oj => by
      have j := j.trans x
      have b := N.deficit_mul_le (𝒦.page i) D θ J (E i) n v nd j (h₁ i) (Lies.compl oj sd.symm) (Lies.compl h₂ nd) (Lies.apart oj h₂ sd)
      have : N.share (𝒦.page i) θ J ≤ (N * D).share (𝒦.page i) θ (J * E i) + 2 * 𝒦.η := by simp only [Amb.deficit_def] at *; linarith
      rw [Amb.share, Amb.share, Amb.mul_rank, mul_comm J] at this
      field_simp at this
      rw [← mul_eq_smul]
      linarith) (b := fun z => by rw [vanish_apply]; sites) (o := Lies.compl h₂ sd)
  have z := f.proportion_part_zero i θ
  have := zero_le (𝒦 := 𝒦.toData) (N := N * D) t.1
  rw [Amb.share, div_le_iff₀ f.valid.rank_pos] at z
  rw [← mul_eq_smul, mul_comm (E i)] at k
  grw [(𝒦.page i).lenHull_le_inf Λ (X * E i) (vanish (N * D).source (N * D).kernel fun _ => θ) (𝒦.zero (N * D) θ),
    (𝒦.page i).lenShare_le_lenShare (vanish (N * D).source (N * D).kernel fun _ => θ) (inf_le_right (a := X * E i) (b := 𝒦.zero (N * D) θ)), z] at k
  have := 𝒦.unit_pos N.gen
  simp only [dim, length, Amb.mul_gen, s.gen, Nat.max_zero, Amb.mul_rank] at k ⊢
  field_simp
  linarith

end Kit.Data
end RankTwoForms.Lift

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
