import Conjectures.Bsd.ClosureEcExistence.EcMetric
/- SPDX-License-Identifier: Apache-2.0 -/
/- Actual elliptic regular functions and normalized section factorization,
   from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2:
   EC/Regular 12283dca302869ff15492538418bc887174a8c08 selected ordinary
   ratio lemmas and EC/Weight 769b6f5bfb0961266ab1875eeb1ca2e80dae7257
   selected section-cost identities. Sec.factor and Geo.metric already
   accepted. No analytic disk estimate is asserted in this file. -/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

open Filter

variable {T : Theta} {d e : ℤ} {z w : Z} {S S' : Set Z} {f g : Z → ℂ}

lemma Regular.restrict (hf : T.Regular d z S f) (h : S' ⊆ S) :
    T.Regular d z S' f := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,a,b,fun x hx ↦ c x (h hx)⟩

lemma Regular.congr (hf : T.Regular d z S f) (h : ∀ x ∈ S, f x = g x) :
    T.Regular d z S g := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,a,b,fun x hx ↦ by rw [←h x hx]; exact c x hx⟩

lemma Sec.regular (hf : T.Sec d z f) : T.Regular d z S f :=
  ⟨0,0,_,_,hf.adjust (add_zero _).symm (add_zero _).symm,T.sec_const 1,by simp⟩

lemma Regular.add (hf : T.Regular d z S f) (hg : T.Regular d z S g) :
    T.Regular d z S (fun x ↦ f x + g x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  obtain ⟨_,_,_,_,a',b',c'⟩ := hg
  refine ⟨_,_,_,_, ((a.mul b').adjust (add_assoc ..) (add_assoc ..)).add
    ((a'.mul b).adjust (by abel) (by abel)), b.mul b',fun x hx ↦ ?_⟩

  exact ⟨mul_ne_zero (c x hx).1 (c' x hx).1, by rw [(c x hx).2,(c' x hx).2]; ring⟩

lemma Regular.neg (hf : T.Regular d z S f) : T.Regular d z S (fun x ↦ -f x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,a.neg,b,fun x hx ↦ ⟨(c x hx).1, by rw [(c x hx).2,neg_mul]⟩⟩

lemma Regular.sub (hf : T.Regular d z S f) (hg : T.Regular d z S g) :
    T.Regular d z S (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Regular.translate (hf : T.Regular d z S f) (u : Z) (h : ∀ x ∈ S', x+u ∈ S) :
    T.Regular d (z+d • u) S' fun x ↦ f (x+u) * phase (d • u) x := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  refine ⟨_,_,_,_,(a.translate u).adjust rfl ?_, b.translate u,fun x hx ↦ ?_⟩
  · rw [add_smul]; exact add_add_add_comm ..
  · obtain ⟨ne,e⟩ := c _ (h x hx)
    exact ⟨mul_ne_zero ne (phase.ne_zero _ _),by rw [e,add_smul,phase.add_left]; ring⟩

/-- Meromorphic function on the elliptic curve, regular on a set. -/
def Ell (T : Theta) (s : Set Pt) (f : Pt → ℂ) :=
  T.Regular 0 0 (pr ⁻¹' s) (fun x ↦ f (pr x))

variable {s s' : Set Pt} {f g : Pt → ℂ}

lemma Ell.regular (hf : T.Ell s f) : T.Regular 0 0 (pr ⁻¹' s) (fun x ↦ f (pr x)) := hf

lemma Ell.restrict (hf : T.Ell s f) (h : s' ⊆ s) : T.Ell s' f :=
  hf.regular.restrict fun _ hx ↦ h hx

lemma Ell.congr (hf : T.Ell s f) (h : ∀ x ∈ s, f x = g x) : T.Ell s g :=
  hf.regular.congr (fun _ hx ↦ h _ hx)

lemma ell_const (T : Theta) (c : ℂ) : T.Ell s fun _ ↦ c := (T.sec_const c).regular

lemma Ell.neg (hf : T.Ell s f) : T.Ell s fun x ↦ -f x := hf.regular.neg

lemma Ell.add (hf : T.Ell s f) (hg : T.Ell s g) :
    T.Ell s fun x ↦ f x + g x := hf.regular.add hg.regular

lemma Ell.sub (hf : T.Ell s f) (hg : T.Ell s g) :
    T.Ell s fun x ↦ f x - g x := hf.regular.sub hg.regular

lemma Ell.translate (hf : T.Ell s f) (P : Pt) (h : ∀ x ∈ s', x+P ∈ s) :
    T.Ell s' fun x ↦ f (x+P) := by
  simpa [Ell] using hf.regular.translate P.up (S' := pr ⁻¹' s') (fun x hx ↦ by
    rw [Set.mem_preimage,map_add,pr_up]; exact h _ hx)

lemma ell_of_sections {N D : Z → ℂ} (hn : T.Sec d z N) (hd : T.Sec d z D)
    (h : ∀ x, pr x ∈ s → D x ≠ 0 ∧ N x = f (pr x) * D x) : T.Ell s f :=
  ⟨_,_,_,_,hn.adjust (zero_add _).symm (zero_add _).symm,hd,h⟩

lemma Ell.sections (hf : T.Ell s f) :
    ∃ d z N D, T.Sec d z N ∧ T.Sec d z D ∧
      ∀ x, pr x ∈ s → D x ≠ 0 ∧ N x = f (pr x) * D x := by
  simpa [Ell,Regular] using hf

end Theta
end OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

def polarN (P) := (E.quad w).diff P

lemma polarN_def (P Q) :
    E.polarN w P Q = E.logN w (P+Q) - E.logN w P - E.logN w Q := rfl

lemma polarN_swap (P Q) : E.polarN w P Q = E.polarN w Q P := (E.quad w).symm P Q

lemma polarN_tors {P} (hp : IsOfFinAddOrder P) (Q) : E.polarN w P Q = 0 := by
  rw [polarN_swap,polarN_def,E.logN_add_tors w Q hp,E.logN_tors w hp]; ring

def weight (d : ℤ) (z x : Z) := Real.exp (d * E.logN w (pr x) + E.polarN w (pr x) (pr z))

lemma weight_pos (d z x) : 0 < E.weight w d z x := Real.exp_pos _

lemma weight_add (d e z t x) :
    E.weight w (d+e) (z+t) x = E.weight w d z x * E.weight w e t x := by
  simp only [weight,Int.cast_add,map_add,←Real.exp_add]; congr 1; ring

lemma weight_zero (d x) : E.weight w d 0 x = Real.exp (d * E.logN w (pr x)) := by simp [weight]

@[simp] lemma weight_zero_zero (x) : E.weight w 0 0 x = 1 := by simp [weight_zero]

lemma weight_tors (d z) {x} (hx : IsOfFinAddOrder (pr x)) : E.weight w d z x = 1 := by
  simp [weight,E.polarN_tors w hx,E.logN_tors w hx]

@[simp] lemma weight_at_zero (d z) : E.weight w d z 0 = 1 := E.weight_tors w d z (by simp)

lemma weight_sub (d e z t x) :
    E.weight w (d-e) (z-t) x = E.weight w d z x / E.weight w e t x := by
  rw [eq_div_iff (E.weight_pos ..).ne',←weight_add,sub_add_cancel,sub_add_cancel]

lemma weight_relabel {z t} (h : pr z = pr t) (d x) :
    E.weight w d z x = E.weight w d t x := by rw [weight,weight,h]


lemma cost_psi (z x) :
    w.v (E.T.psi z x) / E.weight w 1 z x =
    Real.exp (E.logN w (pr z)) * E.delta w (pr x + pr z) := by
  rw [E.v_psi,weight,polarN_def,Int.cast_one,one_mul]
  have he : Real.exp (E.logN w (pr x + pr z)) =
      Real.exp (E.logN w (pr z)) *
      Real.exp (E.logN w (pr x) + (E.logN w (pr x + pr z) -
        E.logN w (pr x) - E.logN w (pr z))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  exact mul_comm _ _

lemma weight_prod_psi {n} (a : Fin n → Z) (x) :
    E.weight w n (∑ i, a i) x = ∏ i, E.weight w 1 (a i) x := by
  simp [weight,map_sum, ←Real.exp_sum, Finset.sum_add_distrib]

lemma cost_factor {d z f} (hf : E.T.Sec d z f) (ne : f ≠ 0) :
    ∃ (n : ℕ) (P : Fin n → Pt) (c : ℝ), d = n ∧ 0 < c ∧
      ∀ x, w.v (f x) / E.weight w d z x = c * ∏ i, E.delta w (pr x - P i) := by
  obtain ⟨n,a,l,c,rfl,h,rfl,hc,e⟩ := hf.factor ne
  refine ⟨n, fun i ↦ -pr (a i), w.v c * ∏ i, Real.exp (E.logN w (pr (a i))), rfl,
    mul_pos (w.v.pos hc) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _),fun x ↦ ?_⟩
  rw [E.weight_relabel w (show pr (l + ∑ i, a i) = pr (∑ i, a i) by rw [map_add,h,zero_add]),
    weight_prod_psi,e,map_mul,map_mul,map_pow,World.v_phase,one_pow,mul_one,map_prod,
    mul_div_assoc,←Finset.prod_div_distrib]
  simp only [cost_psi,Finset.prod_mul_distrib,sub_neg_eq_add,mul_assoc]


lemma cost_zero (d z x) (v : ℂ) :
    w.v v / E.weight w d z x = 0 ↔ v = 0 := by
  simp [weight]

lemma cost_bound_factor {d z f} (hf : E.T.Sec d z f) :
    ∃ (P : Fin d.toNat → Pt) (c : ℝ), 0 ≤ c ∧
      ∀ x, w.v (f x) / E.weight w d z x = c * ∏ i, E.delta w (pr x - P i) := by
  by_cases ne : f = 0
  · exact ⟨0,0,le_rfl,by simp [ne]⟩
  · obtain ⟨n,P,c,rfl,h,e⟩ := E.cost_factor w hf ne
    rw [Int.toNat_natCast]
    exact ⟨P,c,h.le,e⟩

end OAI.NumberTheory.RankCircuits.EC.Geo
