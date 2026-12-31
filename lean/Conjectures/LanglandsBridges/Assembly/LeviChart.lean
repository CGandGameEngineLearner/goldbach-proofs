import Conjectures.LanglandsBridges.Assembly.ParabolicLift
import Conjectures.LanglandsBridges.BridgeV2LeviHeckeLinearExtension
import Conjectures.LanglandsBridges.Assembly.TestSpan
import Conjectures.LanglandsBridges.Assembly.Detect
namespace V1Assembly.TraceRoute
open Conjectures.LanglandsBridges
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {H P : Type} [Group H] [Group P] {J : Subgroup H} {y : H → ℂ}
    {G Λ W S B : Type} [Group G] [AddCommGroup Λ] [Group W] [Fintype W]
    [Group S] [Group B] {φ : S →* B}
    {q : P →* H} {c : P →* ℂˣ}

def LocalLift (J : Subgroup H) (tests : Submodule ℂ ((H ⧸ J →₀ ℂ) × ℂ))
    (q₀ : P →* H) (c : P →* ℂˣ) (C : SatakeChart G Λ W S B φ)
    (P₀ K : Subgroup G) (j : ↥P₀ → P) : Prop := by
  classical
  exact
    let z := C.z
    ∃ (M : Type) (_ : Group M) (D U : Subgroup M)
      (q : ↥P₀ →* M) (s : M →* ↥P₀) (d : M →* ℂˣ)
      (b : Λ → M) (dG dM : Λ → ℂˣ)
      (ι : M →* H) (tw : M →* ℂˣ),
      let K₀ := K.comap P₀.subtype
      let N := U.comap q
      let avg := fun {A : Type} [Group A] (N H : Subgroup A) (g : A → ℂ) =>
        ∑ᶠ a : ↥N ⧸ (H.comap N.subtype), g (Quotient.out a).val
      let satG := fun (f : G → ℂ) (l : Λ) =>
        (dG l : ℂ) * avg N K₀ (fun n => f (s (b l) * n).val)
      let satM := fun (h : M → ℂ) (l : Λ) =>
        (dM l : ℂ) * avg U D (fun u => h (b l * u))
      let value := fun a : Λ → ℂ => ∑ᶠ l, a l * (z (Multiplicative.ofAdd l) : ℂ)

      (∀ m, q (s m) = m) ∧
      (∀ p ∈ K₀, q p ∈ D) ∧
      (∀ m ∈ D, s m ∈ K₀ ∧ d m = 1 ∧ ι m ∈ J ∧ tw m = 1) ∧
      (∀ u ∈ U, d u = 1) ∧
      (∀ l, dG l = dM l * d (b l)) ∧
      (∀ i l, ∀ a ∈ U, ∀ t ∈ U, (b i * a)⁻¹ * (b l * t) ∈ D → i = l) ∧
      (∀ g n (r : Fin n → M),
        (∀ x, x ∈ DoubleCoset.doubleCoset g D D ↔ ∃ a, (r a)⁻¹*x ∈ D) →
        (∀ a t, (r a)⁻¹*r t ∈ D → a = t) →
        ∃ w, (testSum J (fun l => ι (r l)) (fun _ => 1),w) ∈ tests ∧
          (tw g : ℂ) * w = value (satM (Set.indicator (DoubleCoset.doubleCoset g D D) (fun _ => 1)))) ∧
      (∀ x, q₀ (j x) = ι (q x) ∧ c (j x) = d (q x) * tw (q x)) ∧
      ∀ h l, (C.poly h).coeff (Multiplicative.ofAdd l) =
        satG (Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => 1)) l

theorem LocalLift.apply
    {tests : Submodule ℂ ((H ⧸ J →₀ ℂ) × ℂ)} {C : SatakeChart G Λ W S B φ}
    {P₀ K : Subgroup G} {j : ↥P₀ → P} (data : LocalLift J tests q c C P₀ K j)
    (ρ : Representation ℂ H (orbit y)) (v : orbit y)
    (fix : ∀ a ∈ J, ρ a v = v)
    (eig : ∀ n (r : Fin n → H) w, (testSum J r (fun _ => 1),w) ∈ tests →
      ∑ a, ρ (r a) v = w • v) :
    C.LeviData P₀ K v (fun x => inflate ρ q c (j x) v) := by
  classical
  obtain ⟨M,_,D,U,p,s,d,b,dG,dM,ι,tw,sec,proj,units,uni,modu,sep,test,link,poly⟩ := data
  let τ := inflate ρ ι tw
  refine ⟨M,inferInstance,D,U,p,s,d,b,dG,dM,τ,sec,proj,?_,uni,modu,sep,?_,?_,poly⟩
  · intro a ha
    obtain ⟨m,h,k,t⟩ := units a ha
    refine ⟨m,h,?_⟩
    change (tw a : ℂ) • ρ (ι a) v = v
    rw [t,Units.val_one,one_smul,fix _ k]
  · intro h T bi reps
    refine (BridgeV2LeviHeckeLinearExtension M Λ (orbit y) D U b (fun l => (dM l : ℂ))
      (fun l => (C.z (Multiplicative.ofAdd l) : ℂ)) (fun a => τ a v) v sep ?_
      h T bi reps.1 reps.2).2
    intro g n r cov inj
    obtain ⟨w,mem,eval⟩ := test g n r cov inj
    have e (a) : tw (r a) = tw g := by
      obtain ⟨u,hu,t,ht,eq⟩ := DoubleCoset.mem_doubleCoset.mp
        ((cov (r a)).mpr ⟨a,by simp⟩)
      rw [eq,map_mul,map_mul,(units u hu).2.2.2,(units t ht).2.2.2,one_mul,mul_one]
    have te (a) : τ (r a) v = (tw g : ℂ) • ρ (ι (r a)) v := by
      change (tw (r a) : ℂ) • ρ (ι (r a)) v = (tw g : ℂ) • ρ (ι (r a)) v
      rw [e]
    simp_rw [te]
    rw [← Finset.smul_sum,eig _ _ _ mem,← mul_smul]
    exact congrArg (fun t : ℂ => t • v) eval
  intro x
  change (c (j x) : ℂ) • ρ (q (j x)) v =
    (d (p x) : ℂ) • (tw (p x) : ℂ) • ρ (ι (p x)) v
  rw [(link x).1,(link x).2,Units.val_mul,mul_smul]
#print axioms LocalLift.apply
end V1Assembly.TraceRoute
