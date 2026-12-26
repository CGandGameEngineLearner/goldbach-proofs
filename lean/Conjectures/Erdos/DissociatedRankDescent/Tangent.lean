import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Small
import Conjectures.Erdos.DissociatedRankDescent.Retain

/-! For light directions choose a price and a reward factor simultaneously.
Each choice lies on the same affine line in the two parameters. -/

namespace RankDescent

private lemma tangent {m P x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hm : 1 ≤ m) (hp : 1 ≤ P) (hs : m ≤ P^2)
    (hsmall : (1+x*m)*(1-x) ≤ P)
    (hopt : (m+1)^2 ≤ 4*m*P ∨ 1+x*m ≤ m*(1-x)) :
    ∃ q a : ℝ, q ≤ 1 ∧ 1 ≤ a ∧ (m*q+1)^2 ≤ 4*m*a ∧ P*(q-x) = a*(1-x) := by
  rcases hopt with h|h
  · exact ⟨1,P,le_rfl,hp,by simpa using h,rfl⟩
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hp0 : 0 < P := lt_of_lt_of_le zero_lt_one hp
  have hc : 0 < 1-x := sub_pos.mpr hx'
  let s := 1+x*m
  have hs0 : 0 ≤ s := by unfold s; positivity
  by_cases hu : m*(1-x) ≤ s*P
  · refine ⟨(2*s-1)/m, s*P/(m*(1-x)), ?_, (one_le_div (by positivity)).mpr hu, ?_, ?_⟩
    · rw [div_le_iff₀ hm0]
      unfold s
      linarith
    · rw [mul_div_cancel₀ _ hm0.ne', ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have hb : s*(1-x) ≤ P := hsmall
      linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hs0 hm0.le)]
    · unfold s
      field_simp
      ring
  · let u := m*(1-x)/P
    have hu0 : 0 ≤ u := by unfold u; positivity
    have hu' : s ≤ u := (le_div_iff₀ hp0).mpr (le_of_not_ge hu)
    have hu2 : u^2 ≤ m := by
      unfold u
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hs' : m*(1-x) ≤ m := mul_le_of_le_one_right hm0.le (by linarith)
      exact (pow_le_pow_left₀ (by positivity) hs' 2).trans (by nlinarith)
    refine ⟨x+(1-x)/P,1,?_,le_rfl,?_,?_⟩
    · rw [← le_sub_iff_add_le', div_le_iff₀ hp0]
      exact le_mul_of_one_le_right hc.le hp
    · rw [mul_add, ← mul_div_assoc]
      have hu1 : m*x + u + 1 ≤ 2*u := by unfold s at hu'; linarith
      exact (pow_le_pow_left₀ (by positivity) hu1 2).trans (by linarith)
    · field_simp
      ring

private theorem light_price {x R m P N L : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hm : 1 ≤ m) (hp : 1 ≤ P) (hs : m ≤ P^2) (h : Admissible x R m P)
    (hl : (1+x*m)*(1-x) ≤ R) (hf : P*(N-L) ≤ (1-x)*N) :
    ∃ q a : ℝ, q ≤ 1 ∧ 1 ≤ a ∧ (m*q+1)^2 ≤ 4*m*a ∧ x*N ≤ q*N-a*(N-L) := by
  have ha : (1+x*m)*(1-x) ≤ P := by
    rcases lt_or_ge P R with h'|h'
    · exact h.small h'
    · exact hl.trans h'
  obtain ⟨q,a,hq,h1,hd,he⟩ := tangent hx hx' hm hp hs ha (h.light hl)
  refine ⟨q,a,hq,h1,hd,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < P by linarith)
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ a by linarith),
    congrArg (fun y => y*N) he]

open Finset Submodule Module

variable {ι : Type}
section
variable [LinearOrder ι] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {S I : Finset ι} {D : Finset (Finset ι)} {w : ι → ℕ} {u : ι → F} {z : ℝ}

theorem Support.sharp (A : Support S D w I u z) (ho : Antitone w)
    (P : ι → ℝ) (hP : ∀ i ∈ S, 1 ≤ P i)
    (hsize : ∀ i ∈ S, (w i : ℝ) ≤ P i ^ 2)
    (x R : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (hR : x*R = 4)
    (had : ∀ i ∈ S, Admissible x R (w i) (P i))
    (hfail : ∀ i ∈ S, P i * (mass S w - loss D w i) ≤ (1-x) * mass S w) :
    (x * (1 - x * (1-x)/4) - x ^ 2 / 4) * mass S w ≤ 2*z := by
  let H := I.filter fun i => R < (1+x*w i)*(1-x)
  have hc : 0 ≤ 1-x := sub_nonneg.mpr hx'.le
  have hex (i : ι) : ∃ q a : ℝ, q ≤ 1 ∧ 1 ≤ a ∧
      (i ∈ I → i ∉ H → ((w i : ℝ)*q+1)^2 ≤ 4*w i*a ∧
        x*mass S w ≤ q*mass S w - a*(mass S w - loss D w i)) := by
    by_cases hi : i ∈ I ∧ i ∉ H
    · have hiS := A.sub hi.1
      have hl : (1+x*w i)*(1-x) ≤ R := le_of_not_gt fun h => hi.2 (mem_filter.mpr ⟨hi.1,h⟩)
      obtain ⟨q,a,hq,ha,hqa⟩ := light_price hx hx' (by exact_mod_cast A.pos i hiS : (1:ℝ) ≤ w i)
        (hP i hiS) (hsize i hiS) (had i hiS) hl (hfail i hiS)
      exact ⟨q,a,hq,ha,fun _ _ => hqa⟩
    · exact ⟨1,1,le_rfl,le_rfl,fun h hn => (hi ⟨h,hn⟩).elim⟩
  choose q a hq ha hqa using hex
  refine A.mixed_bound ho H (filter_subset _ _) ?_ x _ hx
    (sub_le_self _ (by positivity)) ?_ q a (fun i _ => hq i) (fun i _ => ha i)
    (fun i hi hn => (hqa i hi hn).1) ?_
  · intro i hi j _ hij hj
    refine mem_filter.mpr ⟨hi, (mem_filter.mp hj).2.trans_le ?_⟩
    gcongr
    exact ho hij
  · intro i hi
    obtain ⟨hiI,hbig⟩ := mem_filter.mp hi
    have hiS := A.sub hiI
    have hr : R ≤ P i := by
      by_contra! h
      exact (not_lt_of_ge ((had i hiS).small h)) (h.trans hbig)
    have hn : mass I w ≤ mass S w :=
      sum_le_sum_of_subset_of_nonneg A.sub (by intros; positivity)
    have hL := sub_nonneg.mpr ((A.loss_le hiI).trans hn)
    have h0 : 4 ≤ x * P i := hR ▸ mul_le_mul_of_nonneg_left hr hx
    linarith only [mul_le_mul_of_nonneg_right h0 hL, mul_le_mul_of_nonneg_left (hfail i hiS) hx]
  · intro i hi
    obtain ⟨hI, hn⟩ := mem_sdiff.mp hi
    exact (hqa i hI hn).2

end

private theorem price_gain {t : ℝ} (ht : 5 ≤ t) :
    let x := 2 / (t-1)
    2 < t * (x * (1 - x * (1-x)/4) - x ^ 2 / 4) := by
  have hh : 0 < t-1 := by linarith
  dsimp
  field_simp
  linarith

/-- There is an input direction with large compensated survival. -/
theorem sharp_projection [de : DecidableEq ι] {E : Type}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (S : Finset ι) (v : ι → E) (w : ι → ℕ) (P : ι → ℝ)
    (hr : 5 ≤ finrank ℝ E) (hspan : span ℝ (v '' (S : Set ι)) = ⊤)
    (hv : ∀ i ∈ S, v i ≠ 0) (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v j ∉ ℝ ∙ v i)
    (hw : ∀ i ∈ S, 0 < w i) (hP : ∀ i ∈ S, 1 ≤ P i)
    (hsize : ∀ i ∈ S, (w i : ℝ) ≤ P i ^ 2)
    (had : ∀ i ∈ S, Admissible (2 / ((finrank ℝ E : ℝ)-1)) (2*((finrank ℝ E : ℝ)-1))
      (w i) (P i)) :
    ∃ i ∈ S, (1 - 2 / ((finrank ℝ E : ℝ) - 1)) * mass S w <
      P i * (mass S w - loss (lines S v) w i) := by
  obtain ⟨o, ho⟩ := weight_order w
  let : LinearOrder ι := o
  have heq : de = o.toDecidableEq := Subsingleton.elim _ _
  subst de
  by_contra! hfail
  let t : ℝ := finrank ℝ E
  let x := 2 / (t-1)
  let c := x * (1 - x * (1-x)/4) - x^2/4
  have ht : 5 ≤ t := by unfold t; exact_mod_cast hr
  have ht0 : 0 < t := by linarith
  have hd : 0 < t-1 := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x < 1 := by unfold x; rw [div_lt_iff₀ hd]; linarith
  have hc : 2 < t * c := price_gain ht
  have hpos : 0 < finrank ℝ E := by omega
  have hn : S.Nonempty := by
    obtain ⟨_, _, _, A⟩ := support_exists S v w hpos hspan hv hp hw zero_lt_one
    exact A.live.mono A.sub
  have hN : 0 < mass S w := sum_pos (fun j hj => Nat.cast_pos.mpr (hw j hj)) hn
  let δ := (t*c-2) * mass S w / 4
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hc) hN) (by norm_num)
  obtain ⟨_, _, _, A⟩ := support_exists S v w hpos hspan hv hp hw hδ
  have hu : c * mass S w ≤ 2 * ((mass S w + δ) / t) :=
    A.sharp ho P hP hsize x (2*(t-1)) hx hx' (by unfold x; field_simp; ring) had hfail
  rw [← mul_div_assoc, le_div_iff₀' ht0] at hu
  unfold δ at hδ hu
  linarith only [hu,hδ]

variable {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]

/-- Cutting a direction costs at least its fiber dimension and preserves the span
and every sign class of the quotient. -/
theorem sharp_step (A : Finset E) (hspan : span ℝ (A : Set E) = ⊤)
    (hv : ∀ i ∈ A, i ≠ 0) (hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ -j)
    (hr : 5 ≤ finrank ℝ E) :
    ∃ i ∈ A, ∃ B : Finset (E ⧸ ℝ ∙ i),
      let f := (ℝ ∙ i).mkQ
      span ℝ (B : Set (E ⧸ ℝ ∙ i)) = ⊤ ∧
      (∀ b ∈ B, b ≠ 0) ∧ (∀ b ∈ B, ∀ c ∈ B, b ≠ -c) ∧
      (∀ b ∈ B, ∃ a ∈ A, f a = b) ∧
      (∀ a ∈ A, f a ≠ 0 → f a ∈ B ∨ -f a ∈ B) ∧
      finrank ℝ (E ⧸ ℝ ∙ i) + 1 = finrank ℝ E ∧
      0 < dim (fiber A i) ∧ dim (fiber A i) + dim B ≤ dim A ∧
      (1 - 2 / ((finrank ℝ E : ℝ) - 1)) * A.card <
        2 ^ (dim (fiber A i) - 1) * B.card := by
  classical
  obtain ⟨S, hS, hdir, hs, hsum⟩ := directions A hv
  let w (j : E) := (fiber A j).card
  let P (j : E) := (2 : ℝ) ^ (dim (fiber A j) - 1)
  have hw (j : E) (hj : j ∈ S) : 0 < w j := card_pos.mpr
    ⟨j, mem_fiber.mpr ⟨hS hj, mem_span_singleton_self j⟩⟩
  have hP (j : E) (_ : j ∈ S) : 1 ≤ P j := one_le_pow₀ (by norm_num)
  have hsize (j : E) (hj : j ∈ S) : (w j : ℝ) ≤ P j^2 := by
    unfold w P
    exact_mod_cast (fiber_small A hv hp (hS hj)).2
  have had (j : E) (hj : j ∈ S) : Admissible (2 / ((finrank ℝ E : ℝ)-1))
      (2*((finrank ℝ E : ℝ)-1)) (w j) (P j) := by
    let : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
    exact admissible_dim hr (fiber A j) (fun a h => hv a (mem_fiber.mp h).1)
      (fun a h b k => hp a (mem_fiber.mp h).1 b (mem_fiber.mp k).1) (hw j hj)
  obtain ⟨i, hi, hbig⟩ := sharp_projection S id w P hr (hs.trans hspan)
    (fun j hj => hv j (hS hj)) hdir hw hP hsize had
  let L := ℝ ∙ i
  let f := L.mkQ
  obtain ⟨B, hB, hb, hn, hc⟩ := sign_reps (A.image f) no_fixed_neg
  have hc' (a : E) (ha : a ∈ A) : f a ≠ 0 → f a ∈ B ∨ -f a ∈ B :=
    hc (f a) (mem_image_of_mem f ha)
  have ht : span ℝ ((A.image f : Finset (E ⧸ L)) : Set (E ⧸ L)) = ⊤ := by
    rw [coe_image, ← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
    exact L.mkQ_surjective
  refine ⟨i, hS hi, B, sign_span ht hc, hb, hn, fun b h => mem_image.mp (hB h),
    hc', ?_, (fiber_small A hv hp (hS hi)).1, ?_, ?_⟩
  · rw [← finrank_span_singleton (K := ℝ) (hv i (hS hi))]
    exact L.finrank_quotient_add_finrank
  · have hq := dim_quotient A (fiber A i) f.toAddMonoidHom
      (fun a ha => (mem_fiber.mp ha).1) (fun a ha => by
        change f a = 0
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact (mem_fiber.mp ha).2)
    obtain ⟨C,hC,hind,hcard⟩ := dim_witness B
    exact (Nat.add_le_add_left (by rw [← hcard]; exact le_dim (hC.trans hB) hind) _).trans hq
  · have hkeep := retain A S B f i hi hS hv hp hdir hb L.ker_mkQ hc'
    have he : mass S w = A.card := by unfold mass w; exact_mod_cast hsum
    rw [← he]
    exact hbig.trans_le (mul_le_mul_of_nonneg_left hkeep (by unfold P; positivity))

end RankDescent
