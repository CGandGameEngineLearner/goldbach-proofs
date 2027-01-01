import Regular145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

def line (L : Type) [Field L] : Subalgebra L (L → L) where
  carrier := {g | ∃ p : Polynomial L, ∀ x, g x = p.eval x}
  algebraMap_mem' c := ⟨Polynomial.C c,fun x => (Polynomial.eval_C).symm⟩
  zero_mem' := ⟨0,fun x => (Polynomial.eval_zero).symm⟩
  one_mem' := ⟨1,fun x => (Polynomial.eval_one).symm⟩
  add_mem' := by
    rintro g h ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x => by rw [Pi.add_apply,hp,hq,Polynomial.eval_add]⟩
  mul_mem' := by
    rintro g h ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun x => by rw [Pi.mul_apply,hp,hq,Polynomial.eval_mul]⟩

theorem line_eq [Infinite K] {g h : L → L} (hg : g ∈ line L) (hh : h ∈ line L)
    (e : ∀ x : K, g (algebraMap K L x) = h (algebraMap K L x)) : g = h := by
  obtain ⟨p,hp⟩ := hg
  obtain ⟨q,hq⟩ := hh
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap K L).injective).mono ?_
    rintro _ ⟨x,rfl⟩
    exact (hp _).symm.trans ((e x).trans (hq _))
  funext x
  rw [hp,hq,he]

#print axioms line_eq

def modes (L : Type) [Field L] (r : ℕ) : Subalgebra L (SplitPoints r L → L) where
  carrier := weightSpan L r
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (weightSpan L r).smul_mem c weightSpan.one
  zero_mem' := (weightSpan L r).zero_mem
  one_mem' := weightSpan.one
  add_mem' := (weightSpan L r).add_mem
  mul_mem' := weightSpan.mul

theorem modes_eq [IsAlgClosed K] {g h : SplitPoints r L → L}
    (hg : g ∈ modes L r) (hh : h ∈ modes L r)
    (e : ∀ x : SplitPoints r K, g (change (algebraMap K L) x) = h (change (algebraMap K L) x)) :
    g = h := by
  funext t
  exact sub_eq_zero.mp (dense (K := K) (g-h) ((modes L r).sub_mem hg hh)
    (fun x => sub_eq_zero.mpr (e x)) t)

#print axioms modes_eq
