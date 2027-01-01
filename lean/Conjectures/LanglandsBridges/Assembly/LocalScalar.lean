import Conjectures.LanglandsBridges.BridgeV1NormalizedSatakeParabolicRestriction
import Conjectures.LanglandsBridges.Assembly.CosetSum
import Conjectures.LanglandsBridges.Assembly.LocalReps
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
#print axioms BridgeV1NormalizedSatakeParabolicRestriction
def LocalSatakeInput (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (P K : Subgroup G) (v : V) (F : ↥P → V) (c : G → ℂ) : Prop := by
  classical
  exact
    ∃ (M Λ : Type) (_ : Group M) (_ : AddCommGroup Λ) (D U : Subgroup M)
      (q : ↥P →* M) (s : M →* ↥P) (d : M →* ℂˣ)
      (b : Λ → M) (dG dM : Λ → ℂˣ) (z : Multiplicative Λ →* ℂˣ)
      (π : Representation ℂ M V),
      let J := K.comap P.subtype
      let B := U.comap q
      let supportReps := fun {A : Type} [Group A] (H : Subgroup A)
        (h : A → ℂ) (S : Finset A) =>
        (∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ H → x = y) ∧
        (∀ x, h x ≠ 0 → ∃ y ∈ S, y⁻¹*x ∈ H)
      let bi := fun {A : Type} [Group A] (H : Subgroup A) (h : A → ℂ) =>
        ∀ x, ∀ k ∈ H, h (k*x) = h x ∧ h (x*k) = h x
      let avg := fun {A : Type} [Group A] (N H : Subgroup A) (g : A → ℂ) =>
        ∑ᶠ a : ↥N ⧸ (H.comap N.subtype), g (Quotient.out a).val
      let satG := fun (f : G → ℂ) (l : Λ) =>
        (dG l : ℂ) * avg B J (fun n => f (s (b l) * n).val)
      let satM := fun (h : M → ℂ) (l : Λ) =>
        (dM l : ℂ) * avg U D (fun u => h (b l * u))
      let value := fun a : Λ → ℂ => ∑ᶠ l, a l * (z (Multiplicative.ofAdd l) : ℂ)
      (∀ m, q (s m) = m) ∧
      (∀ p ∈ J, q p ∈ D) ∧
      (∀ m ∈ D, s m ∈ J ∧ d m = 1 ∧ π m v = v) ∧
      (∀ u ∈ U, d u = 1) ∧
      (∀ l, dG l = dM l * d (b l)) ∧
      (∀ i j, ∀ a ∈ U, ∀ c ∈ U, (b i * a)⁻¹ * (b j * c) ∈ D → i = j) ∧
      (∀ (h : M → ℂ) (T : Finset M), bi D h → supportReps D h T →
        (∑ m ∈ T, h m • π m v) = value (satM h) • v) ∧
      (∀ x, F x = (d (q x) : ℂ) • π (q x) v) ∧
      ∀ h, c h = value (satG (Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => 1)))

theorem localSatakeScalar (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (P K : Subgroup G) (v : V) (F : ↥P → V) (c : G → ℂ)
    (H : LocalSatakeInput G V P K v F c)
    (iw : ∀ x : G, ∃ y : G, y ∈ P ∧ y⁻¹*x ∈ K)
    (h : G) (n : ℕ) (p : Fin n → G)
    (reps : (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h K K) (∃ j, (p j)⁻¹*x ∈ K)) ∧
      (∀ j k, (p j)⁻¹*p k ∈ K → j = k)) :
    ∃ r : Fin n → ↥P, (∀ j, (r j).val⁻¹*p j ∈ K) ∧ ∑ j, F (r j) = c h • v := by
  classical
  obtain ⟨M,Λ,_,_,D,U,q,s,d,b,dG,dM,z,π,hqs,hq,hs,hu,hd,hi,hlev,hF,hc⟩ := H
  let f := Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => (1 : ℂ))
  obtain ⟨bi,supp,r,hr,nz,uniq,cov⟩ := localReps G P K h n p reps iw
  obtain ⟨_,_,_,_,_,_,T,R,hT,hcov,hR,eig⟩ :=
    BridgeV1NormalizedSatakeParabolicRestriction G M V Λ P K D U q s d b dG dM z π v
      hqs hq hs hu hd hi hlev f bi supp
  have hright : ∀ x : ↥P, ∀ k ∈ K.comap P.subtype, F (x*k) = F x := by
    intro x k hk
    obtain ⟨_,hdk,hπ⟩ := hs _ (hq k hk)
    rw [hF,hF,map_mul,map_mul,hdk,mul_one,map_mul,mul_apply_eq_comp,hπ]
  refine ⟨r,hr,?_⟩
  rw [hc]
  refine Eq.trans (cosetSum G M V P K D q s f T R n r F hqs hq (fun m hm => (hs m hm).1)
    (fun x k hk => (bi x k hk).2) hT.1 hcov
    (fun m => ⟨(hR m).1,(hR m).2.1,(hR m).2.2.1⟩) nz uniq cov hright) (Eq.trans ?_ eig)
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_smul,Finset.sum_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hqa,hnz⟩ := (hR m).1 a ha
  have e1 : f (s m * a).val = 1 := by
    by_cases ht : (s m * a).val ∈ DoubleCoset.doubleCoset h K K
    · exact Set.indicator_of_mem ht _
    · exact False.elim (hnz (Set.indicator_of_notMem ht _))
  rw [hF,map_mul,hqs,hqa,mul_one]
  change _ = (d m : ℂ) • (f (s m * a).val • π m v)
  rw [e1,one_smul]
#print axioms localSatakeScalar
end V1Assembly
