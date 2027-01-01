import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.StereographicChart
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.LocalRigidity
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.CurvatureObstruction
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.PeriodicBeurling

noncomputable section
namespace GeoCD

open scoped Classical Matrix

variable {n : ℕ} {x : Fin n → X} {q Q : ℝ} {i j k : Fin n}

namespace Motion

lemma third (T : Tri x) (i j : Fin n) : ∃ k ∈ T.verts, i ≠ k ∧ j ≠ k := by
  by_contra! h
  have hs : T.verts ⊆ ({i,j} : Finset (Fin n)) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases e : i = k
    · exact Or.inl e.symm
    exact Or.inr (h k hk e).symm
  have hc : T.verts.card = 3 := by
    simp [Tri.verts, T.hf.1, T.hf.2.1, T.hf.2.2.1]
  have hu := Finset.card_insert_le i ({j} : Finset (Fin n))
  rw [Finset.card_singleton] at hu
  have hh := (Finset.card_le_card hs).trans hu
  omega

lemma side (T : Tri x) (hi : i ∈ T.verts) (hj : j ∈ T.verts) (h : i ≠ j) :
    (T.pos j - T.pos i)^6 = 1 := by
  obtain ⟨k,hk,ik,jk⟩ := third T i j
  exact (T.orient hi hj hk h ik jk).2.1

lemma distinct (T : Tri x) (hi : i ∈ T.verts) (hj : j ∈ T.verts) (h : i ≠ j) :
    T.pos i ≠ T.pos j := by
  have he := side T hi hj h
  intro e
  simp [e] at he

lemma adjacent (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (T : Tri x) (hi : i ∈ T.verts) (hj : j ∈ T.verts) (h : i ≠ j) : edge x i j := by
  obtain ⟨k,hk,ik,jk⟩ := third T i j
  exact (T.orient hi hj hk h ik jk).1.edge hx hQ h4

lemma align (hx : net q Q n x) (hQ : Q < H n)
    (T : Tri x) (hi : i ∈ T.verts) (P : Fin n → Prop) (b : Fin n → ℂ)
    (hunit : ∀ j ∈ T.verts, P j → i ≠ j → (b j - b i)^6 = 1)
    (hdir : ∀ j ∈ T.verts, P j → ∀ k ∈ T.verts, P k → face x i j k →
      0 < (x i ⨯₃ x j) ⬝ᵥ x k → b k - b i = ζ * (b j - b i)) :
    ∃ g : Rigid, ∀ j ∈ T.verts, P j → g.val (T.pos j) = b j := by
  by_cases hs : ∃ j ∈ T.verts, P j ∧ i ≠ j
  · obtain ⟨j,hj,pj,ij⟩ := hs
    let u := (b j - b i) / (T.pos j - T.pos i)
    have hu : u^6 = 1 := by
      unfold u
      rw [div_pow, hunit _ hj pj ij, side T hi hj ij, div_one]
    obtain ⟨g,hg⟩ := rigid_exists hu (b i - u * T.pos i)
    have hbase : u * (T.pos j - T.pos i) = b j - b i :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (distinct T hi hj ij).symm)
    refine ⟨g, ?_⟩
    intro k hk pk
    rw [hg]
    suffices h : u * (T.pos k - T.pos i) = b k - b i by linear_combination h
    by_cases ik : i = k
    · rw [← ik, sub_self, sub_self, mul_zero]
    by_cases jk : j = k
    · rw [← jk]; exact hbase
    obtain ⟨hf, _, hpos, hneg⟩ := T.orient hi hj hk ij ik jk
    rcases lt_or_gt_of_ne (hf.det_ne hx hQ) with hn | hp
    · have hflip : 0 < (x i ⨯₃ x k) ⬝ᵥ x j := by
        change 0 < VertexStar.D (x i) (x k) (x j)
        rw [VertexStar.flip]
        exact neg_pos.mpr hn
      apply mul_left_cancel₀ (show ζ ≠ 0 from fun h => by
        have hz := ζ_six
        simp [h] at hz)
      rw [mul_left_comm, ← hneg hn, hbase, ← hdir k hk pk j hj pj hf.swap hflip]
    · rw [hpos hp, mul_left_comm, hbase, ← hdir j hj pj k hk pk hf hp]
  obtain ⟨g,hg⟩ := rigid_exists (u := 1) (by simp) (b i - T.pos i)
  refine ⟨g, ?_⟩
  intro j hj pj
  have he : i = j := Classical.byContradiction fun h => hs ⟨j,hj,pj,h⟩
  rw [hg, ← he, one_mul]
  ring

def regular (x : Fin n → X) (i : Fin n) :=
  (Finset.univ.filter (edge x i)).card = 6

lemma frames (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x) (i : Fin n) :
    ∃ a : Tri x → Rigid, ∀ T S : Tri x, regular x i → i ∈ T.verts → i ∈ S.verts →
      ∀ j ∈ T.verts, j ∈ S.verts → (a T).val (T.pos j) = (a S).val (S.pos j) := by
  by_cases hi : regular x i
  · obtain ⟨r,hr,hr'⟩ := hx.star hQ h4 i hi
    let b := fun j => if i = j then (0:ℂ) else r j
    have hdiff (j : Fin n) (ij : i ≠ j) : b j - b i = r j := by simp [b,ij]
    have hex (T : Tri x) : ∃ a : Rigid, i ∈ T.verts →
        ∀ j ∈ T.verts, a.val (T.pos j) = b j := by
      by_cases ht : i ∈ T.verts
      · obtain ⟨g,hg⟩ := align hx hQ T ht (fun _ => True) b
          (fun j hj _ ij => by rw [hdiff j ij]; exact hr _ (adjacent hx hQ h4 T ht hj ij))
          (fun j _ _ k _ _ hf hp => by
            rw [hdiff k hf.2.1, hdiff j hf.1]
            exact hr' j k hf hp)
        exact ⟨g, fun _ j hj => hg _ hj trivial⟩
      exact ⟨1, fun h => False.elim (ht h)⟩
    choose a ha using hex
    exact ⟨a, fun T S _ it is' j jt js => (ha T it _ jt).trans (ha S is' _ js).symm⟩
  exact ⟨fun _ => 1, fun _ _ h => False.elim (hi h)⟩

def sends (T S : Tri x) (g : Rigid) :=
  ∀ j ∈ T.verts, j ∈ S.verts → g.val (S.pos j) = T.pos j

lemma exists_sends (hx : net q Q n x) (hQ : Q < H n) (T S : Tri x) :
    ∃ g : Rigid, sends T S g := by
  by_cases h : ∃ i ∈ T.verts, i ∈ S.verts
  · obtain ⟨i,it,is'⟩ := h
    obtain ⟨g,hg⟩ := align hx hQ S is' (fun j => j ∈ T.verts) T.pos
      (fun _ _ jt ij => side T it jt ij)
      (fun _ _ jt _ _ kt hf hp => (T.orient it jt kt hf.1 hf.2.1 hf.2.2.1).2.2.1 hp)
    exact ⟨g, fun j jt js => hg j js jt⟩
  exact ⟨1, fun j jt js => False.elim (h ⟨j,jt,js⟩)⟩

lemma sends.unique {T S : Tri x} {g h : Rigid} (hg : sends T S g) (hh : sends T S h)
    (it : i ∈ T.verts) (is' : i ∈ S.verts) (jt : j ∈ T.verts) (js : j ∈ S.verts)
    (ij : i ≠ j) : g = h :=
  rigid_ext (distinct S is' js ij) ((hg _ it is').trans (hh _ it is').symm)
    ((hg _ jt js).trans (hh _ jt js).symm)

lemma sends.comp {T S R : Tri x} {g h : Rigid} (hg : sends T S g) (hh : sends S R h)
    (it : i ∈ T.verts) (is' : i ∈ S.verts) (ir : i ∈ R.verts) :
    (g*h).val (R.pos i) = T.pos i := by
  change g.val (h.val (R.pos i)) = _
  rw [hh _ is' ir, hg _ it is']

lemma choose_transitions (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x) :
    ∃ g : Tri x → Tri x → Rigid, ∃ a : Fin n → Tri x → Rigid,
      ∀ T S, sends T S (g T S) ∧ ∀ i ∈ T.verts, i ∈ S.verts → regular x i →
        g T S = (a i T)⁻¹ * a i S := by
  choose a ha using frames hx hQ h4
  have hs (T S : Tri x) (i : Fin n) (it : i ∈ T.verts) (is' : i ∈ S.verts)
      (hi : regular x i) : sends T S ((a i T)⁻¹ * a i S) := by
    intro j jt js
    change (a i T).val.symm ((a i S).val (S.pos j)) = T.pos j
    rw [← ha i T S hi it is' _ jt js, Equiv.symm_apply_apply]
  have hex (T S : Tri x) : ∃ g : Rigid, sends T S g ∧
      ∀ i ∈ T.verts, i ∈ S.verts → regular x i → g = (a i T)⁻¹ * a i S := by
    by_cases h : ∃ i ∈ T.verts, i ∈ S.verts ∧ regular x i
    · obtain ⟨i,it,is',hi⟩ := h
      refine ⟨_, hs T S i it is' hi, ?_⟩
      intro j jt js hj
      by_cases e : i = j
      · rw [e]
      exact (hs T S i it is' hi).unique (hs T S j jt js hj) it is' jt js e
    obtain ⟨g,hg⟩ := exists_sends hx hQ T S
    exact ⟨g,hg, fun i it is' hi => False.elim (h ⟨i,it,is',hi⟩)⟩
  choose g hg using hex
  exact ⟨g,a,hg⟩

end Motion

open Motion in
lemma net.motions (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x) :
    ∃ g : Tri x → Tri x → Rigid,
      (∀ T S i, i ∈ T.verts → i ∈ S.verts → (g T S).val (S.pos i) = T.pos i) ∧
      ∀ T S R i, i ∈ T.verts → i ∈ S.verts → i ∈ R.verts →
        ((Finset.univ.filter (edge x i)).card = 6 ∨
          ∃ j, j ≠ i ∧ j ∈ T.verts ∧ j ∈ S.verts ∧ j ∈ R.verts) →
        g T S * g S R = g T R := by
  obtain ⟨g,a,hg⟩ := choose_transitions hx hQ h4
  refine ⟨g, fun T S => (hg T S).1, ?_⟩
  intro T S R i it is' ir h
  rcases h with hi | ⟨j,ji,jt,js,jr⟩
  · rw [(hg T S).2 i it is' hi, (hg S R).2 i is' ir hi,
      (hg T R).2 i it ir hi, mul_assoc, mul_inv_cancel_left]
  exact rigid_ext (distinct R ir jr ji.symm)
    (((hg T S).1.comp (hg S R).1 it is' ir).trans ((hg T R).1 _ it ir).symm)
    (((hg T S).1.comp (hg S R).1 jt js jr).trans ((hg T R).1 _ jt jr).symm)


open MeasureTheory Metric

lemma Tri.common (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hclear : ∀ l ∈ charges x, r < dist (stereo (x l)) c)
    (v : X) (hv : v ∈ cap c r) (T S R : Tri x)
    (ht : v ∈ T.cone) (hs : v ∈ S.cone) (hw : v ∈ R.cone) :
    ∃ i, i ∈ T.verts ∧ i ∈ S.verts ∧ i ∈ R.verts ∧
       ((Finset.univ.filter (edge x i)).card = 6 ∨
        ∃ j, j ≠ i ∧ j ∈ T.verts ∧ j ∈ S.verts ∧ j ∈ R.verts) := by
  have shared : ∀ i, T.coeff i v ≠ 0 → i ∈ T.verts ∧ i ∈ S.verts ∧ i ∈ R.verts := by
    intro i hi
    exact ⟨T.coeff_shared hx hQ h4 T ht ht hi,T.coeff_shared hx hQ h4 S ht hs hi,
      T.coeff_shared hx hQ h4 R ht hw hi⟩
  have he : ∃ i, T.coeff i v ≠ 0 := by
    by_contra! h
    have h' := T.expansion_sum v
    simp [h] at h'
    exact cap_ne_zero hv h'.symm
  obtain ⟨i,hi⟩ := he
  obtain ⟨h1,h2,h3⟩ := shared i hi
  refine ⟨i,h1,h2,h3,?_⟩
  by_cases h : ∃ j, j ≠ i ∧ T.coeff j v ≠ 0
  · obtain ⟨j,hj,hj'⟩ := h
    exact Or.inr ⟨j,hj,shared j hj'⟩
  left
  have hv' := T.expansion_sum v
  rw [Finset.sum_eq_single i] at hv'
  · have ha : 0 < T.coeff i v := (ht i).lt_of_ne hi.symm
    have hm := cap_smul hv (inv_pos.mpr ha)
    have hi' : (T.coeff i v)⁻¹ • v = x i := by
      conv_lhs => rhs; rw [← hv']
      rw [inv_smul_smul₀ ha.ne']
    rw [hi'] at hm
    by_contra hne
    exact (hclear i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)).asymm
      (mem_ball.mp (cap_stereo hr hr' (hx.1.1 i) hm))
  · intro j _ hj
    have hh : T.coeff j v = 0 := Classical.byContradiction (fun hj' => h ⟨j,hj,hj'⟩)
    rw [hh,zero_smul]
  · simp

lemma net.frames (hx : net q Q n x) (hn : 3 ≤ n) (hQ : Q < H n) (h4 : noFour x)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hclear : ∀ l ∈ charges x, r < dist (stereo (x l)) c) :
    ∃ σ τ : Tri x → ℂ, (∀ T, (σ T)^6 = 1 ∧ ‖σ T‖ = 1) ∧
    ∀ v ∈ cap c r, ∀ T S : Tri x, v ∈ T.cone → v ∈ S.cone →
      ∀ i ∈ T.verts, i ∈ S.verts → σ T * T.pos i + τ T = σ S * S.pos i + τ S := by
  obtain ⟨g,hg,htri⟩ := hx.motions hQ h4
  have hcov (v) (_ : v ∈ cap c r) := Tri.cell_cover hx hn hQ h4 v
  have h : ∀ v ∈ cap c r, ∀ T S R : Tri x, v ∈ T.cone → v ∈ S.cone → v ∈ R.cone →
      g T S * g S R = g T R := by
    intro v hv T S R ht hs hw
    obtain ⟨i,hi,hj,hk,h'⟩ := Tri.common hx hQ h4 hr hr' hclear v hv T S R ht hs hw
    exact htri T S R i hi hj hk h'
  obtain ⟨m,hm⟩ := trivialize (g := g) (cap_convex c r) Tri.cone_closed Tri.cone_convex hcov h
  choose σ τ hστ using fun T => rigid_spec (m T)
  refine ⟨σ,τ,fun T => ⟨(hστ T).1,(hστ T).2.1⟩,?_⟩
  intro v hv T S ht hs i hi hj
  rw [← (hστ T).2.2, ← (hστ S).2.2, ← hm v hv T S ht hs]
  change _ = (m T).val ((g T S).val (S.pos i))
  rw [hg T S i hi hj]

namespace Tri

def mapped (T : Tri x) (s t : ℂ) (z : ℂ) : ℂ :=
  s * T.onChart z + t / (H n : ℂ)

lemma frame_sum (T : Tri x) (s t : ℂ) (v : X) :
    s*T.flat v + t*(T.height v : ℂ) =
      ∑ i, (T.coeff i v : ℂ) * (s*T.pos i + t) := by
  unfold flat height
  rw [Complex.ofReal_sum, Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mapped_eq (T : Tri x) (s t : ℂ) (z : ℂ) (hn : 0 < n)
    (hh : 0 < T.height (invStereo z)) :
    T.mapped s t z = (s*T.flat (invStereo z) + t*(T.height (invStereo z) : ℂ)) /
      ((H n : ℂ)*(T.height (invStereo z) : ℂ)) := by
  have h₁ : (H n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (H_pos hn).ne'
  have h₂ : (T.height (invStereo z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [mapped,onChart]
  field_simp

lemma mapped_overlap (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x) (hn : 0 < n)
    {z : ℂ} (T S : Tri x) (ht : z ∈ T.region) (hs : z ∈ S.region)
    {a b d e : ℂ} (h : ∀ i ∈ T.verts, i ∈ S.verts → a*T.pos i+b = d*S.pos i+e) :
    T.mapped a b z = S.mapped d e z := by
  have he := T.coeff_overlap hx hQ h4 S ht hs
  have hh : T.height (invStereo z) = S.height (invStereo z) :=
    Finset.sum_congr rfl (fun i _ => he i)
  rw [T.mapped_eq a b z hn (T.height_pos hx hQ ht (invStereo_sphere z)),
    S.mapped_eq d e z hn (S.height_pos hx hQ hs (invStereo_sphere z)),
    frame_sum,frame_sum,hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : T.coeff i (invStereo z) = 0
  · rw [← he i,hi,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [h i (T.coeff_shared hx hQ h4 T ht ht hi) (T.coeff_shared hx hQ h4 S ht hs hi),he]

lemma mapped_coeff (T : Tri x) (s t : ℂ) {z : ℂ}
    (h : DifferentiableAt ℝ T.onChart z) :
    dz (T.mapped s t) z = s * dz T.onChart z ∧
    dbar (T.mapped s t) z = s * dbar T.onChart z := by
  have hd : fderiv ℝ (T.mapped s t) z = s • fderiv ℝ T.onChart z := by
    exact ((h.hasFDerivAt.const_mul s).add_const (t / (H n : ℂ))).fderiv
  simp only [dz,dbar,hd,smul_apply,smul_eq_mul]
  constructor <;> ring

end Tri


structure Selected (x : Fin n → X) (p b : ℂ → ℂ) : Prop where
  mp : Measurable p
  mb : Measurable b
  zero : ∀ z, z ∉ ball (0:ℂ) 1 → p z = 0 ∧ b z = 0
  marker : ∀ m : Tri x → ℂ, ∃ u : ℂ → ℂ, Measurable u ∧ ∀ z ∈ ball (0:ℂ) 1,
    ∃ T : Tri x, z ∈ T.region ∧ p z = dz T.onChart z ∧ b z = dbar T.onChart z ∧ u z = m T
  pick : ∀ z ∈ ball (0:ℂ) 1, ∃ T : Tri x, z ∈ T.region ∧ p z = dz T.onChart z ∧ b z = dbar T.onChart z

lemma net.selection (hx : net q Q n x) (hn : 3 ≤ n) (hQ : Q < H n) (h4 : noFour x) :
    ∃ p b, Selected x p b := by
  obtain ⟨p,b,hp,hb,hz,hm,hs⟩ := select_derivatives (U := ball 0 1)
    isOpen_ball (Tri.region_closed (x := x))
    (fun z _ => Tri.cell_cover hx hn hQ h4 (invStereo z)) Tri.onChart
  exact ⟨p,b,hp,hb,hz,hm,hs⟩

variable {p b : ℂ → ℂ}

lemma Selected.bound (s : Selected x p b) (hx : net q Q n x) (hn : 0 < n)
    (hq : 0 < q) (hQ' : 0 < Q) (hQ : Q < H n) (h4 : noFour x) (z : ℂ) :
    ‖p z‖ ≤ 36*affineBound q Q + 1 ∧ ‖b z‖ ≤ 36*affineBound q Q + 1 := by
  by_cases hz : z ∈ ball (0:ℂ) 1
  · obtain ⟨T,ht,hp,hb⟩ := s.pick z hz
    rw [hp,hb]
    exact wirtinger_bound _ _ (fun v => (T.chart_metric hx hq hQ' hQ h4 hn ht v).1)
  have ha := affineBound_pos hq hQ'
  rw [(s.zero z hz).1,(s.zero z hz).2,norm_zero]
  constructor <;> positivity

lemma Selected.integrable (s : Selected x p b) (hx : net q Q n x) (hn : 0 < n)
    (hq : 0 < q) (hQ' : 0 < Q) (hQ : Q < H n) (h4 : noFour x) :
    IntegrableOn (coefficientError p b) (ball 0 1) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:ℂ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hp : MemLp p 2 (volume.restrict (ball (0:ℂ) 1)) :=
    MemLp.of_bound s.mp.aestronglyMeasurable _ (Filter.Eventually.of_forall fun z =>
      (s.bound hx hn hq hQ' hQ h4 z).1)
  have hb : MemLp b 2 (volume.restrict (ball (0:ℂ) 1)) :=
    MemLp.of_bound s.mb.aestronglyMeasurable _ (Filter.Eventually.of_forall fun z =>
      (s.bound hx hn hq hQ' hQ h4 z).2)
  have hl : MemLp lam 2 (volume.restrict (ball (0:ℂ) 1)) := by
    have hm : Measurable lam := by unfold lam; fun_prop
    apply MemLp.of_bound hm.aestronglyMeasurable 2
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (lam_pos z).le]
      exact lam_le_two _
  exact ((memLp_two_iff_integrable_sq (hp.norm.sub hl).aestronglyMeasurable).mp
    (hp.norm.sub hl)).add ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb)

lemma Selected.energy (s : Selected x p b) (hx : net q Q n x) (hn : 0 < n)
    (hq : 0 < q) (hQ' : 0 < Q) (hQ : Q < H n) (h4 : noFour x) :
    (∫ z in ball (0:ℂ) 1, coefficientError p b z) ≤
      energyFactor Q (5 * Tri.metricFactor q Q) * rescaledEnergy x := by
  have ha := Tri.metricFactor_pos hq hQ'
  apply GN2 hx hn hQ h4 hQ' (by positivity) (s.integrable hx hn hq hQ' hQ h4)
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  obtain ⟨T,ht,hp,hb⟩ := s.pick z hz
  have hnz : ‖z‖ ≤ 1 := by simpa using (mem_ball.mp hz).le
  have hcell := T.cone_iff.mp ht
  obtain ⟨hf,a,b',c,h1,h2,h3,he⟩ := hcell
  refine ⟨T.j,T.k,T.i,⟨hf.cycle,b',c,a,h2,h3,h1,by rw [he]; abel⟩,?_⟩
  have hpos := T.height_pos hx hQ ht (invStereo_sphere z)
  have hnn := faceStrain_nonneg x T.j T.k T.i
  rw [coefficientError,hp,hb,mul_assoc]
  apply wirtinger_metric _ _ (one_le_lam hnz) (by positivity) (T.onChart_orientation hpos)
  exact fun v => (T.chart_metric hx hq hQ' hQ h4 hn ht v).2

lemma Selected.develop (s : Selected x p b) (hx : net q Q n x) (hn : 3 ≤ n)
    (hq : 0 < q) (hQ' : 0 < Q) (hQ : Q < H n) (h4 : noFour x)
    (c : ℂ) (t : ℝ) (ht : 0 < t) (ht' : t < 1/32) (hc : ‖c‖ + 4*t ≤ 1)
    (hclear : ∀ i ∈ charges x, 4*t < dist (stereo (x i)) c) : Develops p b c t := by
  have hn' : 0 < n := by omega
  let U := ball c (4*t)
  have hsub : U ⊆ ball (0:ℂ) 1 := by
    apply ball_subset_ball'
    rw [dist_zero_right,add_comm]
    exact hc
  have h₁ : 0 < 4*t := by positivity
  have h₂ : 4*t < 1 := by linarith
  obtain ⟨σ,τ,hσ,hστ⟩ := hx.frames hn hQ h4 h₁ h₂ hclear
  obtain ⟨u,hu,hpick⟩ := s.marker σ
  have hunit (z) (hz : z ∈ U) : u z ^ 6 = 1 ∧ ‖u z‖ = 1 := by
    obtain ⟨T,_,_,_,h⟩ := hpick z (hsub hz)
    rw [h]
    exact hσ T
  let P (z : ℂ) := u z * p z
  let B (z : ℂ) := u z * b z
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm : ∀ᵐ z ∂volume.restrict U, z ∈ U := ae_restrict_mem measurableSet_ball
  have hP : MemLp P 2 (volume.restrict U) := by
    apply MemLp.of_bound (hu.mul s.mp).aestronglyMeasurable (36 * affineBound q Q + 1)
    filter_upwards [hm] with z hz
    rw [Pi.mul_apply, norm_mul, (hunit z hz).2,one_mul]
    exact (s.bound hx hn' hq hQ' hQ h4 z).1
  have hB : MemLp B 2 (volume.restrict U) := by
    apply MemLp.of_bound (hu.mul s.mb).aestronglyMeasurable (36 * affineBound q Q + 1)
    filter_upwards [hm] with z hz
    rw [Pi.mul_apply, norm_mul, (hunit z hz).2,one_mul]
    exact (s.bound hx hn' hq hQ' hQ h4 z).2
  let F (T : Tri x) := T.mapped (σ T) (τ T)
  have hf (T : Tri x) (z : ℂ) (hz : z ∈ T.region) : DifferentiableAt ℝ T.onChart z :=
    T.onChart_diff (T.height_pos hx hQ hz (invStereo_sphere z))
  refine ⟨P,B,hP,hB,fun z hz => ⟨u z,(hunit z hz).1,(hunit z hz).2,rfl,rfl⟩,?_⟩
  apply weak_of_closed_pieces (U := U) isOpen_ball (convex_ball _ _) (Tri.region_closed (x := x))
    (fun z _ => Tri.cell_cover hx hn hQ h4 (invStereo z)) F _ _ _ P B hP hB
  · intro z hz
    obtain ⟨T,ht,hp,hb,he⟩ := hpick z (hsub hz)
    obtain ⟨hA,hD⟩ := T.mapped_coeff (σ T) (τ T) (hf T z ht)
    refine ⟨T,ht,?_,?_⟩
    · unfold P F
      rw [hA,hp,he]
    · unfold B F
      rw [hD,hb,he]
  · intro z hz T S ht hs
    exact Tri.mapped_overlap hx hQ h4 hn' T S ht hs
      (hστ _ ((invStereo_cap h₁ h₂).mpr hz) T S ht hs)
  · intro T z _ hz
    exact ((hf T z hz).const_mul (σ T)).add_const _
  · refine ⟨Real.sqrt (36*affineBound q Q),?_⟩
    intro T z y hz ht₁ hy ht₂
    have hz' : ‖z‖ ≤ 1 := by simpa using (mem_ball.mp (hsub hz)).le
    have hy' : ‖y‖ ≤ 1 := by simpa using (mem_ball.mp (hsub hy)).le
    unfold F Tri.mapped
    rw [dist_add_right,dist_eq_norm,← mul_sub,norm_mul,(hσ T).2,one_mul,← dist_eq_norm]
    exact T.chart_lipschitz hx hq hQ' hQ h4 hn' ht₁ ht₂ hz' hy'

theorem chart_estimate (hq : 0 < q) (hQ : 0 < Q) : ChartEstimate q Q := by
  let L := 36*affineBound q Q + 1
  let K := energyFactor Q (5*Tri.metricFactor q Q)
  let M := max 2 (max L K)
  have h2 : 2 ≤ M := le_max_left _ _
  have hl : L ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hk : K ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨N,hN⟩ := H_large Q
  refine ⟨M, max 3 N, h2, ?_⟩
  intro n hn x hx h4
  obtain ⟨hn3,hnN⟩ := max_le_iff.mp hn
  have hn' : 0 < n := by omega
  have hh := hN n hnN
  obtain ⟨p,b,s⟩ := hx.selection hn3 hh h4
  refine ⟨p,b,h2,?_,s.integrable hx hn' hq hQ hh h4,?_,s.develop hx hn3 hq hQ hh h4⟩
  · intro z
    obtain ⟨h1,h2'⟩ := s.bound hx hn' hq hQ hh h4 z
    exact ⟨h1.trans hl,h2'.trans hl⟩
  · exact (s.energy hx hn' hq hQ hh h4).trans
      (mul_le_mul_of_nonneg_right hk (energy_pos x hn').le)

end GeoCD
end



theorem Conjectures.EdgePublic.GeoCurvatureDefectTradeoff : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

let H := fun n : ℕ => Real.sqrt ((Real.sqrt 3/2)*(n:ℝ)/(4*Real.pi))
let edge := fun {n : ℕ} (x : Fin n → X) (i j : Fin n) =>
 i ≠ j ∧ ∃ z : X, sphere z ∧ dot z (x i) = dot z (x j) ∧
 ∀ k, k ≠ i → k ≠ j → dot z (x k) < dot z (x i)
let strain := fun (n : ℕ) (x : Fin n → X) (D : X → Prop) =>
 ∑ i, ∑ j, if edge x i j ∧ D (x i) then (H n*chord (x i) (x j)-1)^2 else (0:ℝ)
let net := fun (q Q : ℝ) (n : ℕ) (x : Fin n → X) => good n x ∧
 (∀ i j, i ≠ j → q ≤ H n*chord (x i) (x j)) ∧
 (∀ z, sphere z → ∃ i, H n*chord z (x i) ≤ Q)

∀ q Q : ℝ, 0 < q → 0 < Q → ∃ (c : ℝ) (N : ℕ), 0 < c ∧
 ∀ n ≥ N, ∀ x, net q Q n x →
 (∀ z, sphere z → (Finset.univ.filter (fun i => ∀ j, dot z (x j) ≤ dot z (x i))).card ≤ 3) →
 let D := (Finset.univ.filter (fun i => (Finset.univ.filter (edge x i)).card ≠ 6)).card
 c*H n^2 ≤ (1+(D:ℝ))*(strain n x (fun _ => True)+1/H n^2))) := by
  classical
  refine fun q Q hq hQ => ?_
  obtain ⟨c,N,hc,h⟩ := GeoCD.result_of_chart (GeoCD.chart_estimate hq hQ)
  refine ⟨c, N, hc, ?_⟩
  intro n hn x hx h4
  have h4' : GeoCD.noFour x := by
    intro z hz
    convert! h4 z hz using 1
  have h' := h n hn x hx h4'
  unfold GeoCD.defects GeoCD.strain at h'
  convert! h' using 1
  congr! 12
