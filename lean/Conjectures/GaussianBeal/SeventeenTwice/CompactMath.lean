import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STInner

namespace ST.Cb
open NumberField Ideal

section
variable {K : Type} [Field K] [NumberField K] [Cut K]
  {e f p : G} {P : Ideal (𝓞 K)} (φ : Cb e f →+* 𝓞 K)
  (hi : Function.Injective φ) (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6)

-- A least ideal of nonzero class cannot contain an element of this size.
include hi hs hd in
lemma smallElement (h : Least P) (w : Cb e f) (hw : φ w ∈ P)
    (hn : 0 < (nm w).norm.natAbs) (hb : (nm w).norm.natAbs < absNorm P ^ 2) : False := by
  have he : absNorm (span {φ w})=(nm w).norm.natAbs := by
    rw [absNorm_span_singleton,(transfer φ hi hs hd _).2]
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hw)
  have hnz : P*I ≠ 0 := by
    intro hz
    rw [hI,hz,show (0 : Ideal (𝓞 K))=⊥ from rfl,absNorm_bot] at he
    omega
  have eq := cl_mul hnz
  rw [← hI,cl_one] at eq
  have hm := h.min I (fun h0 => h.nz (by rw [h0,add_zero] at eq;exact eq.symm))
  rw [← he,hI,map_mul,sq] at hb
  exact hb.not_ge (Nat.mul_le_mul_left _ hm)

lemma threeTerms {L : Type} [Field L] [Finite L] (q : ℕ) (hq : Nat.card L=q)
    (hc : q=3*(q/3)+2) (a b : L) (ha : a ≠ 0) (h3 : (3:L) ≠ 0)
    (hh : a^2 + a*b + b^2 = 0) : False := by
  let _ := Fintype.ofFinite L
  have he : a^3=b^3 := by linear_combination (a-b)*hh
  have hb : b ≠ 0 := by intro h;rw [h,zero_pow (by decide)] at he;exact pow_ne_zero _ ha he
  have exp (x : L) (hx : x ≠ 0) : (x^3)^(2*(q/3)+1)=x := by
    have ht := FiniteField.pow_card_sub_one_eq_one x hx
    rw [← Nat.card_eq_fintype_card,hq] at ht
    rw [← pow_mul,show 3*(2*(q/3)+1)=(q-1)*2+1 by omega,pow_succ,pow_mul,ht,one_pow,one_mul]
  have hab : a=b := by rw [← exp a ha,he,exp b hb]
  rw [← hab] at hh
  apply mul_ne_zero h3 (pow_ne_zero 2 ha)
  linear_combination hh

set_option maxHeartbeats 800000 in
lemma oneFactor {L : Type} [Field L] [Finite L] (g : Cb e f →+* L)
    (q : ℕ) (hq : Nat.card L=q) (hc : q=3*(q/3)+2)
    (w : Cb e f) (h3 : g (base e f (3*e*f)) ≠ 0)
    (hn : g (base e f (nm w)) = 0) (hz : g (base e f (adj w).z) ≠ 0) : g w=0 := by
  let F := g.comp (base e f)
  let u := (⟨0,1,0⟩ : Cb e f)
  let v := (⟨0,0,1⟩ : Cb e f)
  let U := g u
  let A := F (adj w).x
  let B := F (adj w).y
  let C := F (adj w).z
  change F (3*e*f) ≠ 0 at h3
  rw [map_mul,map_mul,map_ofNat] at h3
  have hU : U ≠ 0 := by
    have he : U^3 = F e * F f^2 := by
      rw [← map_pow F,← map_mul]
      change (g (⟨0,1,0⟩ : Cb e f))^3 = _
      rw [← map_pow,cubeU];rfl
    intro h0
    rw [h0,zero_pow (by decide)] at he
    exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h3))
      (pow_ne_zero _ (right_ne_zero_of_mul h3)) he.symm
  have hc' : F f * B^2 = A*C := by
    have ht := congrArg Cb.z (adjAdj w)
    have he : f*(adj w).y^2 - (adj w).x*(adj w).z = nm w*w.z := by
      simpa only [adj,times,show ∀ x, base e f x = ⟨x,0,0⟩ from fun _ => rfl,
        zero_mul,mul_zero,add_zero] using ht
    have h := congrArg F he
    change F (nm w)=0 at hn
    rw [map_sub,map_mul,map_pow,map_mul,map_mul,hn,zero_mul,sub_eq_zero] at h
    exact h
  apply (mul_eq_zero.mp (show g w*g (adj w)=0 by rw [← map_mul,adj_id];exact hn)).resolve_right
  intro h0
  have he : A+B*U+C*g v=0 := by
    have id : adj w = base e f (adj w).x + base e f (adj w).y*u + base e f (adj w).z*v := by
      apply Cb.eq <;> simp [u,v,plus,times,show ∀ x, base e f x = ⟨x,0,0⟩ from fun _ => rfl]
    rw [id,map_add,map_add,map_mul,map_mul] at h0
    exact h0
  have hv : U^2=F f*g v := by
    have hu : u^2=base e f f * v := by
      apply Cb.eq <;> simp [u,v,sq,times,show ∀ x, base e f x = ⟨x,0,0⟩ from fun _ => rfl]
    rw [show U=g u from rfl,← map_pow,hu,map_mul];rfl
  apply threeTerms q hq hc (C*U) (F f*B) (mul_ne_zero hz hU)
    (left_ne_zero_of_mul (left_ne_zero_of_mul h3))
  linear_combination C*F f*he + C^2*hv + F f*hc'

include hi hs hd in
lemma shortSingle (h : Least P) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (hg : ¬ p ∣ 3*e*f) (hc : p.norm.natAbs=3*(p.norm.natAbs/3)+2)
    (w : Cb e f) (hn : 0 < (nm w).norm.natAbs)
    (hm : (nm w).norm.natAbs < p.norm.natAbs ^ 2)
    (hw : p ∣ nm w) (hz : ¬ p ∣ (adj w).z) : False := by
  have hq := (residue φ hi hs hd h p hp hb).1
  have HM := (isPrime_of_prime h.pr).isMaximal h.pr.ne_zero
  let _ := Ideal.Quotient.field P
  let g := (Ideal.Quotient.mk P).comp φ
  have eq (a : G) : g (base e f a)=0 ↔ p ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans (vanish_base φ _ hb _)
  apply smallElement φ hi hs hd h w _ hn (by rw [hq];exact hm)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact oneFactor g _ (by rw [← Ideal.absNorm_eq_natCard,hq]) hc w
    (mt (eq _).mp hg) ((eq _).mpr hw) (mt (eq _).mp hz)

include hi hs hd in
lemma shortTriple (h : Least P) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (a b c : Cb e f)
    (ha : 0 < (nm a).norm.natAbs ∧ (nm a).norm.natAbs < p.norm.natAbs ^ 2)
    (hb' : 0 < (nm b).norm.natAbs ∧ (nm b).norm.natAbs < p.norm.natAbs ^ 2)
    (hc : 0 < (nm c).norm.natAbs ∧ (nm c).norm.natAbs < p.norm.natAbs ^ 2)
    (hx : p ∣ (a*b*c).x) (hy : p ∣ (a*b*c).y) (hz : p ∣ (a*b*c).z) : False := by
  have hq := (residue φ hi hs hd h p hp hb).1
  have hi' : φ a * φ b * φ c ∈ P := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    obtain ⟨z,hz⟩ := hz
    have H : a*b*c=base e f p * ⟨x,y,z⟩ := by
      rw [times (base e f p),show base e f p=⟨p,0,0⟩ from rfl]
      simp only [zero_mul,mul_zero,add_zero]
      exact Cb.eq hx hy hz
    rw [← map_mul,← map_mul,H,map_mul]
    exact P.mul_mem_right _ ((vanish_base φ _ hb p).mpr dvd_rfl)
  have ht := isPrime_of_prime h.pr
  rw [← hq] at ha hb' hc
  rcases ht.mem_or_mem hi' with hd'|hd'
  · rcases ht.mem_or_mem hd' with h1|h1
    · exact smallElement φ hi hs hd h _ h1 ha.1 ha.2
    · exact smallElement φ hi hs hd h _ h1 hb'.1 hb'.2
  · exact smallElement φ hi hs hd h _ hd' hc.1 hc.2
end
end ST.Cb
