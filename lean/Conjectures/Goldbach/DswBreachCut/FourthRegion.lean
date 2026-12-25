import Conjectures.Goldbach.DswBreachCut.FourthSample

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Fourth
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1.Balanced
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}


open Zone
variable {u v E w l : ℕ}

structure Long (n u v z Y H d c w l E : ℕ) : Prop where
  region : Region n u v E
  short : w ≤ E
  low : l ≤ E
  order : z ≤ Y
  decomp : z+Y+u = n
  first : d+w = u
  second : c+v = n
  phase : l+c = d+H
  scale : 3*n+5000*E ≤ 2*z+4*u+2*v

lemma Long.sizes (a : Long n u v z Y H d c w l E) :
    1 ≤ H ∧ H ≤ Y ∧ Y ≤ n ∧ z < d+H ∧
    4*l+5*E ≤ z ∧ 4*l+4*H+5*E+(d+H) ≤ z+2*(Y+H) ∧
    4*l+4*H+5*E+Y ≤ z+(d+H)+H := by
  obtain ⟨t,g,h₁,h₂,h₃,h₄,h₅,h₆⟩ := a.region.interval
  have hw := a.region.wide
  obtain ⟨_,h7,h8,h9,h10,h11,h12,h13,h14⟩ := a
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

lemma Long.saving (a : Long n u v z Y H d c w l E) (he : η*n ≤ E) :
    4*(l:ℝ)+4*H+5*(η*n) ≤ z+HighCorner.weight Y H (d+H:ℕ) := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := a.sizes
  have h₁' := (Nat.cast_le (α := ℝ)).mpr h₁
  have h₂' := (Nat.cast_le (α := ℝ)).mpr h₂
  have h₃' := (Nat.cast_le (α := ℝ)).mpr h₃
  push_cast at h₁' h₂' h₃' ⊢
  rw [← sub_le_iff_le_add',HighCorner.weight,le_min_iff,le_min_iff]
  exact ⟨by linarith only [he,h₁'],by linarith only [he,h₂'],
    le_max_of_le_right (by linarith only [he,h₃'])⟩

def outer (c : ℕ) (S : Finset (M F z)) (T h : F[X]) :=
  ((univ : Finset (M F c)).filter fun C => IsCoprime h (T*C.val)) ×ˢ S

lemma samples_eq (ht : T.Monic) (c : ℕ) (S : Finset (M F z)) (W h : F[X]) :
    samples c S W T (-h) 1 =
      (outer c S T h).filter fun i => IsCoprime (i.2.val*W) (T*i.1.val) := by
  ext i
  have he := FruitG1.Cusp.content_unit (monic_one : (1:F[X]).Monic) (ht.mul i.1.property.1)
    (x := -h)
  simp only [one_mul,one_dvd,EuclideanDomain.div_one,IsCoprime.neg_left_iff,true_and] at he
  simp only [samples,pairs,outer,mem_filter,mem_product,mem_univ,he,true_and]
  tauto

lemma sum_eq (ht : T.Monic) (hH : 1 ≤ H) (hψ : ψ ≠ 1) (hd : T.natDegree+c = d+H)
    (S : Finset (M F z)) (W h : F[X]) (Y : ℕ) (ds : Multiset ℕ) (f : F[X] → ℂ)
    (g : M F c × M F z → ℂ) :
    (∑ i ∈ outer c S T h, g i * discrepancy Y d H ds f (T*i.1.val) h (i.2.val*W)) =
    (∑ i ∈ samples c S W T (-h) 1, g i * discrepancy Y d H ds f (T*i.1.val) h (i.2.val*W)) := by
  rw [samples_eq ht,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  split
  · rfl
  rename_i hx
  have hu := (mem_filter.mp (mem_product.mp hi).1).2
  have he : (T*i.1.val).natDegree = d+H := by
    rw [ht.natDegree_mul i.1.property.1,i.1.property.2,hd]
  unfold discrepancy
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun U _ => mul_eq_zero_of_right _ ?_
  rw [centered,column_complete hH hψ (ht.mul i.1.property.1) he hu,add_sub_cancel_left,
    column,ite_eq_right (fun hc => hx (IsCoprime.mul_left_iff.mp hc).1)]


theorem progression (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {κ η : ℝ} (hκ : 0 < κ) (hκ' : κ < 1/10) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v z Y H d c E : ℕ} {W T h : F[X]} {S : Finset (M F z)},
      Long n u v z Y H d c W.natDegree T.natDegree E →
      η*n ≤ E → T.Monic →
      ∀ (ds : Multiset ℕ), (∀ y ∈ ds, κ*n < (y:ℝ)) →
      ∀ f : F[X] → ℂ, (∀ P, ‖f P‖ ≤ 1) →
      ∀ g : M F c × M F z → ℂ, (∀ i ∈ outer c S T h, ‖g i‖ ≤ 1) →
        ‖∑ i ∈ outer c S T h, g i * discrepancy Y d H ds f (T*i.1.val) h (i.2.val*W)‖ ≤
          (Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(Y+z+c) := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let ψ := AddChar.traceChar F (Complex.isPrimitiveRoot_exp p hp.ne_zero)
  have hψ : ψ ≠ 1 := AddChar.traceChar_ne_one _
  filter_upwards [moment_of hκ hκ' ho hψ hη] with n hm
  intro u v z Y H d c E W T h S hs he ht ds hds f hf g hg
  obtain ⟨hH,hy,hY,hz,_⟩ := hs.sizes
  rw [sum_eq ht hH hψ hs.phase]
  exact sample hψ hm ht hs.phase hH hy hY hz (hs.saving he) hds f hf g
    (fun i hi => hg i (by rw [samples_eq ht] at hi;exact (mem_filter.mp hi).1))

end DswBreach.Fourth
