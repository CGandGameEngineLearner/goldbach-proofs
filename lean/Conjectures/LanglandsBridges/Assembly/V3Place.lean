import Conjectures.LanglandsBridges.Assembly.StandardPeriods
import Conjectures.LanglandsBridges.Assembly.V3SingleFamily
import Conjectures.LanglandsBridges.Assembly.V3Recurs
import Conjectures.LanglandsBridges.Assembly.V3Growth
open LiuAssembly LiuSynthesis V1Assembly
namespace LiuEisenstein
set_option maxHeartbeats 4800000
variable {G P S : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ J : Subgroup G}

def V3Place (J : Subgroup G) (d : P → RadicalData Γ) (Z : P → Subgroup G)
    (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G) : Prop := by
  classical
  exact ∃ (T X W : Type) (_ : Group T) (_ : CommGroup X) (_ : Group W) (_ : Fintype W)
    (K B : Subgroup T) (loc : T →* G) (ev : G →* T) (p : ∀ j, Fin (ns j) → T)
    (σ : W →* MulAut X) (pol : S → MonoidAlgebra ℂ X) (ht : X → ℕ)
    (chart : MinimalChart K B pol ns p),
    (∀ j i, gs j i = loc (p j i)) ∧
    (∀ x, ev (loc x) = x) ∧ (∀ b, ev b = 1 → ∀ x, Commute b (loc x)) ∧
    (∀ x ∈ K, loc x ∈ J) ∧ (∀ x ∈ J, ev x ∈ K) ∧
    (∀ w m, ht (σ w m) = ht m) ∧
    (∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (pol j) = pol j) ∧
    (∀ m, ∃ j, (pol j).coeff m ≠ 0 ∧ ∀ x, (pol j).coeff x ≠ 0 →
      ht x < ht m ∨ ∃ w, x = σ w m) ∧
    (∀ j, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (ns j)), ∀ i, (gs j (e i))⁻¹*k*gs j i ∈ J) ∧
    ∀ i, ∃ (M : Subgroup G) (r : ℕ) (z : Multiplicative (Fin r → ℤ) →* T) (U : Subgroup T),
      M ≤ Γ ∧ M ≤ Subgroup.normalizer ((d i).N : Set G) ∧ U.map loc ≤ (d i).N ∧
      (∀ a, loc (z a) ∈ Subgroup.normalizer ((d i).N ⊔ M : Subgroup G).carrier) ∧
      StandardParabolic U K B pol ns p chart z ∧
      ∀ t : ↥(Z i), ∃ m ∈ (d i).N ⊔ M, ∃ a, t.val = m * loc (z a)

theorem V3Place.finite {ns : S → ℕ} {gs : ∀ j, Fin (ns j) → G}
    {d : P → RadicalData Γ} {Z : P → Subgroup G} (data : V3Place J d Z ns gs)
    (ho : IsOpen (J : Set G)) {f : G → ℂ} {c : S → ℂ}
    (fixed : ∀ k ∈ J, ∀ g, f (g*k) = f g) (mem : f ∈ locallyConstantQuotient Γ)
    (eig : ∀ j x, ∑ l, f (x * gs j l) = c j * f x) (i : P) :
    ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ t : ↥(Z i), (fun x => (d i).period.term f (t.val*x)) ∈ D := by
  classical
  obtain ⟨T,X,W,_,_,_,_,K,B,loc,ev,p,σ,pol,ht,chart,eq,split,comm,kj,jk,stable,inv,tri,hp,par⟩ := data
  have law := leviPeriodLaw Γ J ho S ns gs f c ⟨mem.1,fun k hk => funext (fixed k hk)⟩
    (fun j => by funext x;rw [Finset.sum_apply];exact eig j x)
  have gr := graphPeriods Γ J ns gs σ pol ht stable inv tri f c law hp
  have eq' : gs = fun j l => loc (p j l) := funext fun j => funext (eq j)
  rw [eq'] at gr hp
  have pl := placePeriods Γ J K loc ev split comm kj jk ns p pol f c gr hp
  have st := standardPeriods Γ J K loc ns p pol f c pl
  obtain ⟨M,r,z,U,hm,hn,hu,hz,sp,cover⟩ := par i
  obtain ⟨left,_,_,_,_,rest⟩ := st (d i) ho M hm hn
  obtain ⟨D,fd,all⟩ := (rest B chart r 1 (fun _ => by simp) z U hu hz sp).1
  refine ⟨D,fd,fun t => ?_⟩
  obtain ⟨m,hm',a,ha⟩ := cover t
  simpa only [ha,mul_assoc,left m hm'] using all a
#print axioms V3Place.finite
end LiuEisenstein
