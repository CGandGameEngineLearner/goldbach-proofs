import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.ApproxSpec

namespace PRank
noncomputable section
open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain

namespace Approx
open Filter Topology Polynomial

abbrev U : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev u := U.toFilter
lemma ule : u ≤ (atTop : Filter ℕ) := Ultrafilter.of_le _

variable {A D : Type} [CommRing A] [NormedField D]

/-- A coefficient ring in a valued extension together with specializations
converging pointwise to the inclusion. -/
structure Sample (A D : Type) [CommRing A] [NormedField D] where
  incl : A →+* D
  inj : Function.Injective incl
  atN : ℕ → A →+* D
  limits : ∀ a : A, Tendsto (fun n => atN n a) u (𝓝 (incl a))

namespace Sample
variable (s : Sample A D)

def into : A →+* Germ u D := (Germ.coeRingHom u).comp (RingHom.pi s.atN)

lemma eval_limit (p : A[X]) {a : D} {f : ℕ → D} (h : Tendsto f u (𝓝 a)) :
    Tendsto (fun n => p.eval₂ (s.atN n) (f n)) u (𝓝 (p.eval₂ s.incl a)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n c =>
    simp only [eval₂_monomial]
    exact (s.limits c).mul (h.pow n)

lemma eval_germ (p : A[X]) (f : ℕ → D) :
    p.eval₂ s.into (f : Germ u D) = (↑(fun n => p.eval₂ (s.atN n) (f n)) : Germ u D) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add,hp,hq];rfl
  | monomial n c => simp only [eval₂_monomial];rfl

def Alg (f : ℕ → D) : Prop :=
  let _ := s.into.toAlgebra
  IsAlgebraic A (f : Germ u D)

lemma alg_iff {f : ℕ → D} : s.Alg f ↔
    ∃ p : A[X], p ≠ 0 ∧ ∀ᶠ n in u, p.eval₂ (s.atN n) (f n) = 0 := by
  change (∃ p : A[X], p ≠ 0 ∧ p.eval₂ s.into (f : Germ u D) = 0) ↔ _
  simp only [eval_germ]
  exact exists_congr fun _ => and_congr_right' Germ.coe_eq

def Near (f : ℕ → D) (x : D) := s.Alg f ∧ Tendsto f u (𝓝 x)

namespace Near
variable {s} {f g : ℕ → D} {x y : D}

lemma zero (h : s.Near f 0) : ∀ᶠ n in u, f n = 0 := by
  let _ := s.into.toAlgebra
  suffices hh : (f : Germ u D) = 0 from Germ.coe_eq.mp hh
  by_contra hn
  have hal : IsAlgebraic A (f : Germ u D) := h.1
  obtain ⟨p,hp,he⟩ := hal.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  change p.eval₂ s.into (f : Germ u D) = 0 at he
  rw [eval_germ] at he
  have hz : (fun n => p.eval₂ (s.atN n) (f n)) =ᶠ[u] fun _ => 0 := Germ.coe_eq.mp he
  have hz' : p.eval₂ s.incl 0 = 0 :=
    tendsto_nhds_unique ((s.eval_limit p h.2).congr' hz) tendsto_const_nhds
  rw [eval₂_at_zero] at hz'
  exact hp (s.inj (hz'.trans (map_zero _).symm))

lemma nonzero (hf : s.Near f x) (hx : x ≠ 0) : ∀ᶠ n in u, f n ≠ 0 :=
  hf.2.eventually (eventually_ne_nhds hx)

lemma replace (hf : s.Near f x) (h : f =ᶠ[u] g) : s.Near g x := by
  have ha := hf.1
  unfold Alg at ha
  rw [Germ.coe_eq.mpr h] at ha
  exact ⟨ha,hf.2.congr' h⟩

variable [IsDomain A]

lemma sub (hf : s.Near f x) (hg : s.Near g y) :
    s.Near (fun n => f n - g n) (x-y) := by
  let _ := s.into.toAlgebra
  exact ⟨IsAlgebraic.sub (R:=A) (a:=(f:Germ u D)) (b:=(g:Germ u D)) hf.1 hg.1,hf.2.sub hg.2⟩

lemma mul (hf : s.Near f x) (hg : s.Near g y) :
    s.Near (fun n => f n * g n) (x*y) := by
  let _ := s.into.toAlgebra
  exact ⟨IsAlgebraic.mul (R:=A) (a:=(f:Germ u D)) (b:=(g:Germ u D)) hf.1 hg.1,hf.2.mul hg.2⟩

lemma add (hf : s.Near f x) (hg : s.Near g y) :
    s.Near (fun n => f n + g n) (x+y) := by
  let _ := s.into.toAlgebra
  exact ⟨IsAlgebraic.add (R:=A) (a:=(f:Germ u D)) (b:=(g:Germ u D)) hf.1 hg.1,hf.2.add hg.2⟩

lemma div (hf : s.Near f x) (hg : s.Near g y) (hy : y ≠ 0) :
    s.Near (fun n => f n / g n) (x/y) := by
  let _ := s.into.toAlgebra
  refine ⟨?_,hf.2.div hg.2 hy⟩
  change IsAlgebraic A ((f : Germ u D)/(g:Germ u D))
  rw [div_eq_mul_inv]
  exact IsAlgebraic.mul hf.1 (IsAlgebraic.inv hg.1)

lemma equ (hf : s.Near f x) (hg : s.Near g x) : ∀ᶠ n in u, f n = g n := by
  have h := hf.sub hg
  rw [sub_self] at h
  exact h.zero.mono fun _ he => sub_eq_zero.mp he

end Near
end Sample

end Approx

end
end PRank
