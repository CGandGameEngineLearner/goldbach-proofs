import GaussianModel.RankTwo.Lift.FixedFrame.ApproximateFrameBound
import GaussianModel.RankTwo.Lift.Basic.GeneralMatrixBound

set_option maxHeartbeats 600000
noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Set Heights

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N : Amb K P} {X : K.Mod Unit} {v : Weight P} {i : Bool} {θ θ₀ Θ e Λ σ w : ℝ}

def Fixed.SmallErrorBounds (σ Λ e : ℝ) : Prop := 0 < σ ∧ σ ≤ 1 / 99 ∧ 9 ≤ (σ ^ 3)⁻¹ ∧ (σ ^ 3)⁻¹ + 30 ≤ Λ ∧ 0 < e ∧ 99 * e ≤ σ ^ 3 ∧ 99 * e ≤ σ ∧ 99 * Λ ^ 2 * e ≤ σ

def Fixed.halfFrameDegree (σ : ℝ) (i k : Bool) : ℝ := if k = i then 2 - σ else σ

open Fixed

theorem Kit.Fine.loss_le (f : 𝒦.Fine v Λ Θ θ₀ e) (n : N.Valid) (s : N.tot ≤ Λ) (t : θ₀ ≤ θ) : 𝒦.loss N θ + 9 * Λ * (𝒦.H ^ 2 * 𝒦.η) ≤ e * θ := by
  obtain ⟨_, _, _, _, _, _, _⟩ := f.numbers
  have _ : 0 < θ := by linarith
  have _ := n.tot_nonneg
  have : 2 * θ * N.vol * (N.tot + 1) / 𝒦.H ≤ e * θ / 2 := by
    have h := f.large
    grw [‹θ₀ ≤ 1›, show Θ ≤ 𝒦.H by linarith] at h
    · grw [div_le_iff₀ 𝒦.H_pos, show N.vol ≤ Λ * Λ from mul_le_mul ((n.deg_le_tot _).trans s) ((n.deg_le_tot _).trans s) (n.deg_nonneg _) (by positivity),
        show N.tot + 1 ≤ 2 * Λ by linarith]
      nlinarith [show 0 ≤ θ * Λ ^ 3 by positivity]
    · linarith
  have _ : e * θ₀ ≤ e * θ := by gcongr
  have := 𝒦.η_pos
  rw [Kit.Data.loss]
  linarith [f.tiny 4, f.tiny 2, mul_le_mul_of_nonneg_right ‹1 ≤ Λ› (by positivity : 0 ≤ 𝒦.H ^ 4 * 𝒦.η), show 0 ≤ e * θ by positivity]

theorem Kit.dim_le_sq (𝒦 : Kit K P) (N θ X) (Λ : ℝ) (s : N.tot ≤ Λ := by degs) (n : 𝒦.Frame N := by amb) (t : θ ∈ Icc 0 𝒦.H := by degs)
    (x : X ≤ N.source := by amb) : 𝒦.dim N θ X ≤ Λ ^ 2 * N.share 𝒦.w θ X + 𝒦.H ^ 2 * 𝒦.η := by
  have := N.share_nonneg 𝒦.w θ X
  have v := n.valid
  grw [𝒦.dim_le_share N θ X, ← 𝒦.η_le, sq,
    show N.vol ≤ Λ * Λ from mul_le_mul ((v.deg_le_tot _).trans s) ((v.deg_le_tot _).trans s) (v.deg_nonneg _) (v.tot_nonneg.trans s)]

namespace Kit.Data.Cut
variable (f : 𝒦.Fine v Λ Θ θ₀ e) (s : SmallErrorBounds σ Λ e)
include f s

theorem facts (G : 𝒦.Cut i (σ ^ 3)⁻¹ w) (h : |w - (2 - 2 * σ)| ≤ e) : G.Q.IsMatrix G.V ((σ ^ 3)⁻¹ / w) ∧ 𝒦.Rod i (σ ^ 3)⁻¹ G.V ∧
    G.V.size ≤ (σ ^ 3)⁻¹ + 9 ∧ w ∈ Icc 1 2 ∧ 2 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1 ∧ 30 * (𝒦.H ^ 2 * 𝒦.η) ≤ Λ * (𝒦.H ^ 2 * 𝒦.η) ∧ 0 ≤ 𝒦.H ^ 2 * 𝒦.η := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro f.numbers s
  have := 𝒦.η_pos
  have _ : w ∈ Icc 1 2 := by grind
  have _ : 0 ≤ 𝒦.H ^ 2 * 𝒦.η := by positivity
  have _ : 30 * (𝒦.H ^ 2 * 𝒦.η) ≤ Λ * (𝒦.H ^ 2 * 𝒦.η) := by gcongr; linarith
  have _ : 2 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1 := by linarith [f.tiny 2, mul_le_mul_of_nonneg_right ‹e ≤ 1› ‹0 < θ₀›.le]
  exact ⟨G.isMatrix, G.rod, G.size_le, ‹_›, ‹_›, ‹_›, ‹_›⟩

theorem balanced (G : 𝒦.Cut i (σ ^ 3)⁻¹ w) (h : |w - (2 - 2 * σ)| ≤ e) (n : 𝒦.Splits N i w) (g : N.gen ≤ 8) (c : N.count ≤ 9)
    (a : ∀ k, |N.deg k - halfFrameDegree σ i k| ≤ e) (d : Disjoint N.sites G.Q.sites) (t : θ ∈ Icc θ₀ Θ) {η} (x : X ≤ (N * G.Q).source)
    (z : (N * G.V).share 𝒦.w θ X ≤ η) (l : Λ ^ 2 * η ≤ e * θ)
    (k : 𝒦.length (N * G.Q) (N.source * G.Q.source ⊓ 𝒦.zero (N * G.V) θ) (X ⊔ 𝒦.zero (N * G.Q) 𝒦.H) ≤ e * θ) {J} (j : J ≤ X) (y : X ≲ J) :
    σ ^ 2 * (θ - 5 * σ * θ) ≤ 𝒦.length (N * G.Q) X J + σ ^ 2 * (N * G.Q).share 𝒦.w θ J := by
  obtain ⟨m, _, _, ⟨_, _⟩, _, _, _⟩ := G.facts f s h
  have ⟨_, _, _, _, _⟩ := m; have dv := d.mono_right m.subset; have nl := n.late; have av := Lies.apart nl.valid.lies m.valid.lies dv
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro f.numbers (And.intro t s)
  have p : 0 < θ := by linarith
  have a₁ := abs_le.1 (a i)
  have a₂ := abs_le.1 (a !i)
  simp only [halfFrameDegree, Bool.not_eq_self, ↓reduceIte] at a₁ a₂
  rw [abs_le] at h
  have _ : N.size ≤ 14 := by rw [N.size_eq, N.tot_eq i]; linarith [show (N.count : ℝ) ≤ 9 from mod_cast c]
  have fn := nl.frame (by linarith); have fq := fn.mul_const m.const d; have fv := (nl.mul G.plain (G.gen ▸ nl.gen_pos) dv).frame (by rw [Amb.mul_size]; linarith)
  have u : θ ∈ Icc 0 𝒦.H := (by degs); have nqv : (N * G.Q).source ≤ (N * G.V).source := mul_le_mul_of_apart le_rfl m.le (Lies.apart nl.valid.lies m.const.1.lies d) av av
  have h₁ := 𝒦.le_solutions m N θ N.source fn fv (G.gen ▸ nl.gen_pos.le) u d le_rfl (Lies.compl nl.valid.lies d.symm)
  have h₂ := 𝒦.le_dim (N := N) fn u
  have h₃ := 𝒦.dim_le_add (N * G.Q) θ (N.source * G.Q.source ⊓ 𝒦.zero (N * G.V) θ) X fq.valid (sup_le inf_le_left x)
  grw [← 𝒦.length_mono (N * G.Q) le_rfl (sup_le_sup_left (Kit.Data.zero_anti u.2) X) (X := N.source * G.Q.source ⊓ 𝒦.zero (N * G.V) θ) (n := fq.valid) (v := (within_zero (𝒟 := 𝒦.toData) (N := N * G.Q) (θ := 𝒦.H) inf_le_left).trans (Within.of_le le_sup_right))] at k
  have := m.pos
  grw [𝒦.dim_le (N * G.V) θ (N.source * G.Q.source) fv u nqv, add_div, div_le_self 𝒦.η_pos.le ((one_le_div₀ (by positivity)).2 (by linarith)),
    Amb.mul_vol _ _ i, G.deg, G.deg'] at h₁
  have h₄ : 𝒦.dim (N * G.Q) θ J ≤ (N.deg i - w) * N.deg (!i) * (N * G.Q).share 𝒦.w θ J + 2 * (e * θ) := by
    have b := 𝒦.dim_le_sq (N * G.V) θ J Λ (n := fv) (t := u) (x := j.trans (x.trans nqv))
    grw [(N * G.V).share_le_share 𝒦.w θ j fv.valid (x.trans nqv), z, l] at b
    obtain ⟨M, F, _, r₁, r₂, rfl, r₃, _, rfl⟩ := n
    have c := G.dim_le_of_generalMatrix ⟨r₁, r₂, rfl, r₃⟩ M θ J
    grw [show (σ ^ 3)⁻¹ + 9 ≤ Λ by linarith] at c
    simp only [Amb.mul_deg, r₃, add_zero, add_sub_cancel_left]
    linarith [f.loss_le (N := M) (by amb) (by degs) t.1]
  have h₅ := 𝒦.length_triangle (N * G.Q) X J (𝒦.zero (N * G.Q) θ) fq.valid y (within_zero (j.trans x))
  have b : |(N.deg i - w) * N.deg (!i) - σ ^ 2| ≤ e := by rw [abs_le]; constructor <;> nlinarith only [a₁, a₂, h, ‹0 < e›, ‹99 * e ≤ σ›, ‹σ ≤ 1 / 99›]
  rw [abs_le] at b
  have := (N * G.Q).share_nonneg 𝒦.w θ J
  have h₆ : θ * ((N.deg i + (σ ^ 3)⁻¹) * (N.deg (!i) + 0)) / ((σ ^ 3)⁻¹ / w) = θ * (w * N.deg (!i) + N.deg i * N.deg (!i) * w * σ ^ 3) := by field_simp; ring
  have h₇ : θ * (N.deg i * N.deg (!i) * w * σ ^ 3) ≤ θ * (2 * 1 * 2 * σ ^ 3) := by gcongr <;> linarith
  simp only [← 𝒦.dim_def, N.vol_eq i] at h₅ h₂
  linarith [mul_le_mul_of_nonneg_right b.2 this, mul_le_mul_of_nonneg_right b.1 p.le, mul_le_mul_of_nonneg_right ‹99 * e ≤ σ ^ 3› p.le,
    mul_le_mul_of_nonneg_left ((N * G.Q).share_le_depth 𝒦.w θ J) ‹0 < e›.le, f.tiny 2, 𝒦.η_le 2, mul_le_mul_of_nonneg_left t.1 ‹0 < e›.le]

theorem dim_both {w : Bool → ℝ} (G : ∀ i, 𝒦.Cut i (σ ^ 3)⁻¹ (w i)) (h : ∀ i, |w i - (2 - 2 * σ)| ≤ e) (n : 𝒦.Late N) (g : N.gen ≤ 8) (c : N.count ≤ 9)
    (a : ∀ i, |N.deg i - 4| ≤ e) (d : Disjoint N.sites ((G true).Q.sites ∪ (G false).Q.sites)) (d' : Disjoint (G true).Q.sites (G false).Q.sites)
    (t : θ ∈ Icc θ₀ Θ) (x : X ≤ (N * (G true).Q * (G false).Q).source) (z : (N * (G true).V * (G false).Q).share 𝒦.w θ X ≤ 9 * (e * θ))
    (z' : (N * (G true).Q * (G false).V).share 𝒦.w θ X ≤ 9 * (e * θ)) : 𝒦.dim (N * (G true).Q * (G false).Q) θ X ≤ (4 + 15 * σ) * θ := by
  generalize G true = A, G false = B at *
  obtain ⟨⟨qa, va, sa, la, r⟩, _, _, ⟨_, _⟩, _, _, _⟩ := A.facts f s (h _)
  obtain ⟨⟨qb, vb, sb, lb, -⟩, _, _, ⟨_, _⟩, -⟩ := B.facts f s (h _)
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro f.numbers (And.intro t s)
  have p : 0 < θ := (by linarith); have da := d.mono_right subset_union_left; have db := d.mono_right subset_union_right; have dav := da.mono_right sa; have dab := db.union_left d'; have dvb := db.union_left (d'.mono_left sa)
  simp only [Bool.forall_bool, abs_le] at a h
  have _ : N.size ≤ 19 := (by rw [N.size_eq, N.tot_def]; linarith [show (N.count : ℝ) ≤ 9 from mod_cast c]); have fn := n.frame (by linarith); have fa := fn.mul_const qa da; have fab := fa.mul_const qb dab
  have u : θ ∈ Icc 0 𝒦.H := (by degs); have ab := Lies.apart fa.valid.lies qb.1.lies dab; have bv := Lies.apart fa.valid.lies vb.lies (dab.mono_right sb); have av := Lies.apart n.valid.lies va.lies dav
  have v : 𝒦.Frame (N * A.V) := (n.mul A.plain (A.gen ▸ n.gen_pos) dav).frame (by rw [Amb.mul_size]; linarith); have fvb := v.mul_const qb dvb; have fav := (fa.late.mul B.plain (B.gen ▸ fa.late.gen_pos) (dab.mono_right sb)).frame (by rw [Amb.mul_size, Amb.mul_size, qa.size]; linarith)
  have y : X ≤ (N * A.V * B.Q).source := x.trans (mul_le_mul_of_apart (mul_le_mul_of_apart le_rfl la (Lies.apart n.valid.lies qa.1.lies da) av av) le_rfl ab ab (Lies.apart v.valid.lies qb.1.lies dvb))
  have y' : X ≤ (N * A.Q * B.V).source := x.trans (mul_le_mul_of_apart le_rfl lb ab bv bv)
  obtain ⟨o, h₀⟩ := v.dim_const (Q := B.Q) qb dvb u y
  have ow := o.inf (within_zero (𝒟 := 𝒦.toData) (θ := θ) x)
  have h₁ := A.solutions_le N θ N.source (N.source * A.Q.source ⊓ 𝒦.zero (N * A.V) θ) (N.deg true) inf_le_left (n := n) (t := u) (d := da) (x := le_rfl) (o := Lies.compl n.valid.lies da.symm)
  have h₂ := B.solutions_le (N * A.Q) θ (N.source * A.Q.source ⊓ 𝒦.zero (N * A.V) θ) (X ⊓ 𝒦.zero (N * A.V) θ * B.Q.source) (N.deg false) (n := fa.late) (t := u) (d := dab) (x := inf_le_left) (o := Class.inf _ (Lies.compl fa.valid.lies dab.symm) (Lies.compl (v.lies_zero θ) dvb.symm))
    (by change _ ≤ ((N * A.Q).source ⊓ 𝒦.zero (N * A.V) θ) * B.Q.source; rw [inf_mul_eq ab (Lies.apart (v.lies_zero θ) qb.1.lies dvb)]; exact inf_le_inf_right _ x)
  have h₃ := 𝒦.length_le_add_inf (N * A.Q * B.Q) X (𝒦.zero (N * A.V) θ * B.Q.source) (𝒦.zero (N * A.Q * B.Q) θ) fab.valid ow
  have h₄ : 𝒦.length (N * A.Q * B.Q) X (𝒦.zero (N * A.V) θ * B.Q.source) ≤ 𝒦.length (N * A.V * B.Q) X (𝒦.zero (N * A.V) θ * B.Q.source) := by
    rw [mul_right_comm N A.V, 𝒦.length_eq_const (N * B.Q) A.V A.Q _ _ r, mul_right_comm N B.Q]
    exact le_mul_of_one_le_left (𝒦.length_nonneg (N * A.Q * B.Q) _ _ fab.valid) ((one_le_div₀ (by positivity)).2 (by linarith))
  have h₅ := 𝒦.dim_le_sq (N * A.V * B.Q) θ X Λ (n := fvb) (t := u) (x := y)
  have h₆ := 𝒦.dim_le_sq (N * A.Q * B.V) θ X Λ (n := fav) (t := u) (x := y')
  grw [z] at h₅
  grw [z'] at h₆
  have k (i) : 1 - w i / N.deg i ∈ Icc 0 1 := by
    cases i <;> exact ⟨sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by linarith)), sub_le_self _ (div_nonneg (by linarith) (by linarith))⟩
  have ⟨_, _⟩ := k true
  have ⟨_, _⟩ := k false
  replace h₁ : 𝒦.dim (N * A.Q) θ (N.source * A.Q.source ⊓ 𝒦.zero (N * A.V) θ) ≤ (1 - w true / N.deg true) * (θ * N.vol) + e * θ := by
    grw [𝒦.dim_of_le (N := N * A.V) inf_le_right, 𝒦.dim_le N θ N.source fn u le_rfl] at h₁
    linarith [f.loss_le (N := N) n.valid (by degs) t.1, 𝒦.η_le 2, mul_le_mul_of_nonneg_right (k true).2 𝒦.η_pos.le]
  grw [h₁, 𝒦.dim_le_dim (N * A.Q * B.V) θ (inf_le_left (a := X)) fav.valid y'] at h₂
  have h₇ : (1 - w false / N.deg false) * ((1 - w true / N.deg true) * (θ * N.vol)) ≤ (4 + 13 * σ) * θ := by
    have _ : 0 < N.deg true := by linarith
    have _ : 0 < N.deg false := by linarith
    rw [Amb.vol]
    field_simp
    nlinarith only [a, h, ‹0 < e›, ‹99 * e ≤ σ›, ‹σ ≤ 1 / 99›]
  simp only [← 𝒦.dim_def] at h₃
  linarith [abs_le.1 h₀, f.loss_le (N := N * A.Q) fa.valid (by degs) t.1, mul_le_mul_of_nonneg_right ‹99 * e ≤ σ› p.le,
    mul_le_mul_of_nonneg_right ‹99 * Λ ^ 2 * e ≤ σ› p.le, mul_pos ‹0 < σ› p, mul_le_mul_of_nonneg_right (k false).2 (mul_pos ‹0 < e› p).le]

end Kit.Data.Cut
end RankTwoForms.Lift

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
