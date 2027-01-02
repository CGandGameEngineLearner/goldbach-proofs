import Conjectures.LanglandsBridges.Assembly.LiuV4.ChartTransfer
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
variable {F E I J K N : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
  [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
  {σ : G F →* Equiv.Perm I} {τ : G F →* Equiv.Perm K}
  {S : Set (MvPolynomial (ICv.Z I) ℤ)} {T : Set (MvPolynomial (ICv.Z K) ℤ)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U K (B F))}
  {b : J → M I (B F)} {c : N → M K (B F)}
  (e : B F →+* E)


theorem twistRel (g : G F) (a : G F → H) (x y : H) :
    y.val.val = tw (fun k => (a k).val) σ g x.val.val ↔
      ∀ i j, ((a g)⁻¹ * y * a g).val.val (σ g i) (σ g j) = g (x.val.val i j) := by
  let z := Matrix.of fun i j => g (x.val.val ((σ g)⁻¹ i) ((σ g)⁻¹ j))
  let v := (a g).val
  have h : y.val.val = v.val * z * v.inv ↔ v.inv * y.val.val * v.val = z := by
    constructor
    · intro he
      rw [he, ← mul_assoc, ← mul_assoc, v.inv_val, one_mul, mul_assoc, v.inv_val, mul_one]
    · intro he
      rw [← he, ← mul_assoc, ← mul_assoc, v.val_inv, one_mul, mul_assoc, v.val_inv, mul_one]
  rw [tw,twist_eq,h]
  constructor
  · intro ht i j
    change (v.inv * y.val.val * v.val) (σ g i) (σ g j) = _
    rw [ht]
    simp [z]
  · intro ht
    ext i j
    simpa [v,z] using ht ((σ g)⁻¹ i) ((σ g)⁻¹ j)

theorem transferAction (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hs : stable H σ)
    (t : H ≃* Q) (d : G F → H)
    (act : ∀ g (x y : H), y.val.val = tw (fun k => (d k).val) σ g x.val.val ↔
      (t y).val.val = tw (fun k => (t (d k)).val) τ g (t x).val.val)
    (se : ∀ x : H, sep F x.val.val ↔ sep F (t x).val.val)
    (sa : SAct H (fun k => (d k).val) σ) (ma : Multi H (fun k => (d k).val) σ) :
    SAct Q (fun k => (t (d k)).val) τ ∧ Multi Q (fun k => (t (d k)).val) τ := by
  have ex (g) (x : H) := twisted hH hs (d := fun k => (d k).val) (fun k => (d k).property) g _ x.property
  constructor
  · intro g z hz
    obtain ⟨x,hx⟩ := t.surjective ⟨z,hz⟩
    rw [← show (t x).val = z from congrArg Subtype.val hx]
    obtain ⟨y,hy⟩ := ex g x
    rw [← (act g x y).mp hy, ← se, ← se, hy]
    exact sa g _ x.property
  · intro g h z hz
    obtain ⟨x,hx⟩ := t.surjective ⟨z,hz⟩
    rw [← show (t x).val = z from congrArg Subtype.val hx]
    obtain ⟨y,hy⟩ := ex h x
    obtain ⟨w,hw⟩ := ex (g*h) x
    rw [← (act _ x w).mp hw,← (act _ x y).mp hy]
    exact (act g y w).mp (by rw [hw,hy,ma g h _ x.property])
#print axioms transferAction
end LiuGlobalTransfer.Extension
