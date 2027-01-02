import Conjectures.LanglandsBridges.Assembly.LiuV4.RationalChart
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 5000000
variable {F P I K : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {σ : G F →* Equiv.Perm I} {τ : G F →* Equiv.Perm K}
  {S : Set (MvPolynomial (ICv.Z I) ℤ)} {T : Set (MvPolynomial (ICv.Z K) ℤ)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U K (B F))}
  {E : P → Type} [∀ v, Field (E v)] (e : ∀ v, B F →+* E v)

theorem ratTransfer (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hQ : ∀ x, x ∈ Q ↔ ICv.good T x)
    (t : H ≃* Q) (d : G F → H)
    (fix : ∀ a : H, fixM (fun g => (d g).val) σ a.val.val ↔
      fixM (fun g => (t (d g)).val) τ (t a).val.val)
    (j : ∀ v, U I (E v)) (k : ∀ v, U K (E v))
    (hj : ∀ v, ICv.good S (j v)) (hk : ∀ v, ICv.good T (k v))
    (A : ∀ v, Subgroup (U I (E v))) (D : ∀ v, Subgroup (U K (E v)))
    (ha : ∀ v x, x ∈ A v → ICv.good S x) (hd : ∀ v x, x ∈ D v → ICv.good T x)
    (u : ∀ v, A v ≃* D v)
    (hu : ∀ v (x : A v) (a : H), x.val = j v * ICv.mp (e v) a.val * (j v)⁻¹ →
        (u v x).val = k v * ICv.mp (e v) (t a).val * (k v)⁻¹)
    (mem : ∀ v (a : H), fixM (fun g => (d g).val) σ a.val.val →
      j v * ICv.mp (e v) a.val * (j v)⁻¹ ∈ A v)
    (x : ∀ v, A v) :
    RatChart e d σ j (fun v => (x v).val) ↔
      RatChart e (t ∘ d) τ k (fun v => (u v (x v)).val) := by
  rw [ratChart_iff e hH d j _ hj (fun v => ha v _ (x v).property),
    ratChart_iff e hQ (t ∘ d) k _ hk (fun v => hd v _ (u v (x v)).property)]
  conv_rhs => rw [t.surjective.exists]
  refine exists_congr fun a => (and_congr_right fun h => ?_).trans (and_congr (fix a) Iff.rfl)
  apply forall_congr'
  intro v
  refine ⟨hu v (x v) a,fun he => ?_⟩
  let z : A v := ⟨_,mem v a h⟩
  have eq : x v = z := (u v).injective (Subtype.ext (he.trans (hu v z a rfl).symm))
  exact congrArg (fun w : A v => w.val) eq

theorem ratMem {L : Type} [Field L] [TopologicalSpace L]
    (ι : B F →+* L) (hH : ∀ x, x ∈ H ↔ ICv.good S x) (d : G F → H)
    (j : U I L) (hj : ICv.good S j) (A : Subgroup (U I L))
    (ha : Chart ι S (fun g => (d g).val) σ j A)
    (a : H) (h : fixM (fun g => (d g).val) σ a.val.val) :
    j * ICv.mp ι a.val * j⁻¹ ∈ A := by
  let := ι.toAlgebra
  obtain ⟨R,hr⟩ := ICv.groupE ι S H hH
  have hj' := (hr _).mpr hj
  refine (ha _).mpr ⟨(hr _).mp (R.mul_mem (R.mul_mem hj' ((hr _).mpr
    (ICv.go ι ((hH _).mp a.property)))) (R.inv_mem hj')),?_⟩
  change j.inv * (j.val * ι.mapMatrix a.val.val * j.inv) * j.val ∈ _
  rw [← mul_assoc,← mul_assoc,j.inv_val,one_mul,mul_assoc,j.inv_val,mul_one]
  exact subset_closure ⟨a.val.val,h,rfl⟩
#print axioms ratTransfer
end LiuGlobalTransfer.Extension
