import Conjectures.LanglandsBridges.Assembly.LaurentGraph
import Conjectures.LanglandsBridges.Assembly.LaurentValues
import Conjectures.LanglandsBridges.Assembly.LaurentAction
import Conjectures.LanglandsBridges.Assembly.LaurentReduce
open LiuAssembly LiuSynthesis V1Assembly
namespace LiuEisenstein
set_option maxHeartbeats 5400000
set_option maxRecDepth 6200
variable {G S P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ J : Subgroup G} {d : P → RadicalData Γ} {Z : P → Subgroup G}
    {ns : S → ℕ} {gs : ∀ j, Fin (ns j) → G} {n : ℕ} {D : Chart n}

theorem familyFinite [Finite P] (one : V3Place J d Z ns gs) (ho : IsOpen (J : Set G))
    (hc : IsCompact (J : Set G)) {H : G → ℝ} (red : V3Reduction d Z H)
    (E : D.Ω → G → ℂ) (mem : ∀ x, E x ∈ locallyConstantQuotient Γ)
    (fix : ∀ x, ∀ j ∈ J, ∀ g, E x (g*j) = E x g) (q : S → TorusRing n)
    (eig : ∀ x j g, ∑ l, E x (g * gs j l) = D.ev x (q j) * E x g) :
    (Submodule.span (TorusRing n) (Set.range fun g => Values.mk (D := D) (fun x => E x g))).FG := by
  classical
  have : Algebra.FiniteType ℂ (TorusRing n) := AddMonoidAlgebra.finiteType_of_fg ℂ (Fin n → ℤ)
  have : IsNoetherianRing (TorusRing n) := Algebra.FiniteType.isNoetherianRing ℂ _
  let F : G → Values D := fun g => Values.mk (fun x => E x g)
  let C : P → G → Values D := fun p g => Values.mk (fun x => (d p).period.term (E x) g)
  have eq (g h : G) (hg : g ∈ DoubleCoset.doubleCoset h Γ J) : F g = F h := by
    obtain ⟨γ,hγ,u,hu,hg⟩ := DoubleCoset.mem_doubleCoset.mp hg
    apply Values.inj
    funext x
    change E x g = E x h
    rw [hg,fix x u hu,(mem x).1 _ hγ]
  refine reduceRows (R := TorusRing n) red ho hc F C eq ?_ ?_
  · intro p g h collapse
    apply Values.inj
    funext x
    change (d p).period.term (E x) g = E x h
    have hi : (d p).period.integrand (E x) g =
        (d p).period.integrand (fun _ => E x h) g := by
      funext t
      exact congrFun (congrArg Values.val (eq _ h (collapse t.out⁻¹))) x
    rw [Period.term,hi]
    exact (d p).period.term_constant _ _
  intro p b
  obtain ⟨M,hm,hn,R,T,W,_,_,_,_,_,_,_,_,_,_,_,inc,inj,ρ,r,L,z,cover,trans,sat⟩ := one.algebra p
  let K := (d p).N ⊔ M
  let Y := DoubleCoset.Quotient (K : Set G) (J : Set G)
  let cl := DoubleCoset.mk K J
  let g : D.Ω → Y → ℂ := fun x y => (d p).period.term (E x) y.out
  have law (x : D.Ω) := leviPeriodLaw Γ J ho S ns gs (E x) (fun j => D.ev x (q j))
    ⟨(mem x).1,fun k hk => funext (fix x k hk)⟩
    (fun j => by funext y; rw [Finset.sum_apply]; exact eig x j y) (d p) ho M hm hn
  have down (x : D.Ω) (y : G) : g x (cl y) = (d p).period.term (E x) y := (law x).2.2.2.1 y
  have he (x : D.Ω) (j : S) :
      ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) (g x) = D.ev x (q j) • g x := by
    funext y
    have h := sat j (g x) y.out
    change ρ _ (g x) (cl y.out) = ∑ l, g x (cl (y.out * gs j l)) at h
    rw [show cl y.out = y from DoubleCoset.out_eq' y] at h
    rw [h]
    simp only [down]
    exact (law x).2.2.2.2.1 j y.out
  let f := fun a => C p (z a * b)
  have fin := actionFinite (W := W) inc inj ρ L D.Ω D.ev Values.val Values.inj
    Values.add Values.sm q g he f (cl b) (fun a x => by rw [trans,down];rfl)
  apply Submodule.FG.of_le fin
  apply Submodule.span_mono
  rintro _ ⟨t,rfl⟩
  obtain ⟨m,hmem,a,ha⟩ := cover t
  refine ⟨a,Values.inj ?_⟩
  funext x
  change (f a).val x = (C p (t.val*b)).val x
  rw [ha,mul_assoc]
  exact ((law x).1 m hmem (z a * b)).symm
#print axioms familyFinite
end LiuEisenstein
