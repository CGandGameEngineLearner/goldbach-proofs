import Conjectures.LanglandsBridges.Assembly.DualLevel
import Conjectures.LanglandsBridges.AssemblyGelfandHeckeCommutation

namespace LiuSynthesis
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    [DecidableEq I] (U : Set I) {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (Adeles G K) V)
    (J : U → Type) (a : ∀ v, J v → G v.val)
    (n : ∀ v, J v → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (σ : ∀ v : U, G v.val → G v.val)
    (hi : ∀ v, Function.Involutive (σ v))
    (hm : ∀ v g h, σ v (g * h) = σ v h * σ v g)
    (hc : ∀ v g, σ v g ∈ DoubleCoset.doubleCoset g (K v.val) (K v.val))

include hb hi hm hc

/-- Same-place commutation on a local fixed vector. -/
theorem singlePlaceComm (v : U) (j k : J v) (x : V)
    (hx : ∀ g ∈ K v.val, τ (RestrictedProduct.mulSingle K v.val g) x = x) :
    heckeSum G K τ v.val (b v j) (heckeSum G K τ v.val (b v k) x) =
    heckeSum G K τ v.val (b v k) (heckeSum G K τ v.val (b v j) x) := by
  let π : Representation ℂ (G v.val) V := τ.comp (RestrictedProduct.mulSingleMonoidHom K v.val)
  simp only [heckeSum_apply]
  exact Conjectures.LanglandsBridges.AssemblyGelfandHeckeCommutation
    (G v.val) V (K v.val) (σ v) π (hi v) (hm v) (hc v)
    (a v j) (a v k) (n v j) (n v k) (b v j) (b v k) (hb v j) (hb v k) x hx

/-- Supplies the commutation input to realizeFromPair. -/
theorem samePlaceComm (L : ∀ i, Subgroup (G i)) (hgood : ∀ i ∈ U, L i = K i)
    (v : U) (j k : J v) (x : V) (hx : LevelFixed G K τ L x) :
    heckeSum G K τ v.val (b v j) (heckeSum G K τ v.val (b v k) x) =
    heckeSum G K τ v.val (b v k) (heckeSum G K τ v.val (b v j) x) := by
  apply singlePlaceComm G K U τ J a n b hb σ hi hm hc
  exact fun g hg => hx v.val g (by rwa [hgood _ v.property])

/-- Supplies the commutation input to realizeFromDual. -/
theorem goodPlaceComm (v : U) (j k : J v) (x : V)
    (hx : ∀ g ∈ level G K U, τ g x = x) :
    heckeSum G K τ v.val (b v j) (heckeSum G K τ v.val (b v k) x) =
    heckeSum G K τ v.val (b v k) (heckeSum G K τ v.val (b v j) x) := by
  apply singlePlaceComm G K U τ J a n b hb σ hi hm hc
  exact fun g hg => hx _ (fixedSingle G K U v g hg)

end LiuSynthesis

#print axioms LiuSynthesis.singlePlaceComm
#print axioms LiuSynthesis.samePlaceComm
#print axioms LiuSynthesis.goodPlaceComm
