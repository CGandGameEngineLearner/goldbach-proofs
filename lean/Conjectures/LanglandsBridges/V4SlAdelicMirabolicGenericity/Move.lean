import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Avg
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Change
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Annihilate

namespace MG
theorem move {F A V : Type} [Field F] [CommRing A] [Algebra F A] [AddCommGroup V]
    [Module ℂ V] {n : ℕ} (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (j : Fin n)
    (hj : 0 < j.val) (P : V → ℂ)
    (hi : ∀ h : G A n, Rat F h → Rows j.val h → Rows j.val h⁻¹ → ∀ v, P (π h v) = P v)
    (hz : ∀ ν : ((Fin j.val → A) → ℂ) →ₗ[ℂ] ℂ, plus ν → ∀ v,
      ν (fun x => ((ψ (x ⟨j.val-1,by omega⟩))⁻¹ : ℂˣ).val * P (π (col j x) v)) = 0)
    (ν : ((Fin j.val → A) → ℂ) →ₗ[ℂ] ℂ) (hν : plus ν) (v : V) (a : Fin j.val → F)
    (ha : a ≠ 0) :
    ν (fun x => ((ψ (∑ i, algebraMap F A (a i) * x i))⁻¹ : ℂˣ).val * P (π (col j x) v)) = 0 := by
  obtain ⟨h,f,hr,h1,h2,hc,he⟩ := MG.change (A := A) j hj a ha
  have hp : plus (shift ν f) := by
    refine ⟨hν.1,?_⟩
    intro y g
    obtain ⟨x,rfl⟩ := f.surjective y
    change ν (fun t => g (f t + f x)) = ν (fun t => g (f t))
    simpa only [map_add] using hν.2 x (fun t => g (f t))
  have hh (x : Fin j.val → A) : π (col j (f x)) (π h v) = π h (π (col j x) v) := by
    change (π (col j (f x)) * π h) v = (π h * π (col j x)) v
    rw [← map_mul,← map_mul,hc]
  refine Eq.trans ?_ (hz (shift ν f) hp (π h v))
  change ν _ = ν (fun x => ((ψ (f x ⟨j.val-1,by omega⟩))⁻¹ : ℂˣ).val *
    P (π (col j (f x)) (π h v)))
  congr 1
  funext x
  rw [he,hh,hi h hr h1 h2]

end MG
