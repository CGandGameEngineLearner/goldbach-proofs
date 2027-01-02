import Conjectures.LanglandsBridges.Assembly.LiuV4.FormOrigin
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension Filter
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
variable {F : Type} [Field F] {m n : ℕ}
  {σ : G F →* Equiv.Perm (Fin n)}
  {H : Subgroup (U (Fin m) (B F))} {Q : Subgroup (U (Fin n) (B F))}
  {S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ)}

def Descent (σ : G F →* Equiv.Perm (Fin n)) (x : M (Fin n) (B F)) :=
  sep F x ∧ ∀ g : G F, ∀ i j, x (σ g i) (σ g j) = g (x i j)

def QuasiChart (σ : G F →* Equiv.Perm (Fin n)) (t : H ≃* Q) :=
  ClosedModel H ∧ SepPoly F t ∧ SepPoly F t.symm ∧
  ∀ g : G F, ∀ x : H, ∃ y : H, (∀ i j, y.val.val i j = g (x.val.val i j)) ∧
    ∀ i j, (t y).val.val (σ g i) (σ g j) = g ((t x).val.val i j)

theorem quasiLink (p : ℕ) [Fact p.Prime] [CharP F p]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (ho : IsOpen (σ.ker : Set (G F))) (hQ : ClosedModel Q)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x) (st : stable Q σ)
    (t : H ≃* Q) (chart : QuasiChart σ t)
    (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (D : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup ↥(D v))
    (hd : ∀ v g, g ∈ D v ↔ ICv.good S g ∧ g.val ∈ closure
      {x : M (Fin n) (E (V v)) | ∃ y, Descent σ y ∧ ∀ i k, x i k=coeV (V v) (y i k)})
    (hk : ∀ v, ∀ g : D v, g ∈ K v ↔ ∀ i k, g.val.val i k ∈ O (V v) ∧ g.val.inv i k ∈ O (V v)) :
    Link H t V (fun _ => 1) D K (fun x => ∃ y, Descent σ y ∧
      ∀ v i k, (x v).val.val i k = coeV (V v) (y i k)) := by
  classical
  obtain ⟨hc,hf,hb,eq⟩ := chart
  let rot := fun (g : G F) (x : M (Fin n) (B F)) =>
    Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))
  have fixed (x : M (Fin n) (B F)) : (sep F x ∧ ∀ g, rot g x = x) ↔ Descent σ x := by
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h g i j
      have he := congrArg (fun a => a (σ g i) (σ g j)) (h g).symm
      simpa [rot] using he
    · intro h g
      ext i j
      simpa [rot] using (h g (σ g⁻¹ i) (σ g⁻¹ j)).symm
  have hh : ∀ g : G F, ∀ x : H, ∃ y : H, (∀ i j, y.val.val i j = g (x.val.val i j)) ∧
      (t y).val.val = rot g (t x).val.val := by
    intro g x
    obtain ⟨y,hy,h⟩ := eq g x
    refine ⟨y,hy,?_⟩
    ext i j
    simpa [rot] using h (σ g⁻¹ i) (σ g⁻¹ j)

  let tw₀ := fun (g : G F) (x : M (Fin n) (B F)) =>
    (1 : Q).val.val * rot g x * (1 : Q).val.inv
  have te (g x) : tw₀ g x = rot g x := by
    change (1 : M (Fin n) (B F)) * rot g x * 1 = _
    rw [one_mul,mul_one]
  have act (g : G F) (x : H) : ∃ y : H, (∀ i j, y.val.val i j = g (x.val.val i j)) ∧
      (t y).val.val = tw₀ g (t x).val.val := by rw [te]; exact hh g x
  have hs (g : G F) (x : U (Fin n) (B F)) (_ : x ∈ Q) (hx : sep F x.val) : sep F (tw₀ g x.val) := by
    rw [te]
    intro i j
    exact IsSeparable.map g.toAlgHom g.injective (hx (σ g⁻¹ i) (σ g⁻¹ j))
  have hm (g k : G F) (x : U (Fin n) (B F)) (_ : x ∈ Q) :
      tw₀ (g*k) x.val = tw₀ g (tw₀ k x.val) := by
    rw [te,te,te]
    ext i j
    simp only [rot,Matrix.of_apply,mul_inv_rev,map_mul,Equiv.Perm.mul_apply]
    rfl
  have one (v) : ICv.good S (1 : U (Fin n) (E (V v))) := by
    have z : ICv.mp (coeV (V v)) (1 : U (Fin n) (B F)) = 1 := by
      apply Units.ext
      ext i j
      simp [ICv.mp,Matrix.one_apply]
    rw [← z]
    exact ICv.go _ ((hq 1).mp Q.one_mem)
  let desc := fun x => sep F x ∧ ∀ g, tw₀ g x = x
  have des : desc = Descent σ := by
    funext x
    simp only [desc,te,fixed]
  let j := fun v => (1 : U (Fin n) (E (V v)))
  have ij (v) (i k : Fin n) : (j v).val i k ∈ O (V v) ∧ (j v).inv i k ∈ O (V v) := by
    change (1 : M (Fin n) (E (V v))) i k ∈ O (V v) ∧ (1 : M (Fin n) (E (V v))) i k ∈ O (V v)
    by_cases h : i=k <;> simp [Matrix.one_apply,h]
  have ji (v) : (j v).inv = 1 := rfl
  have jv (v) : (j v).val = 1 := rfl
  have mem (v) (g : U (Fin n) (E (V v))) : g ∈ D v ↔ ICv.good S g ∧
      (j v).inv * g.val * (j v).val ∈ closure {x : M (Fin n) (E (V v)) | ∃ y, desc y ∧
          ∀ i k, x i k=coeV (V v) (y i k)} := by
    rw [des]
    simpa only [ji,jv,one_mul,mul_one] using hd v g
  let rat := fun x : Restricted (fun v => ↥(D v)) K => ∃ y, desc y ∧ ∀ v,
      (x v).val.val = (j v).val * (Matrix.of fun i k => coeV (V v) (y i k)) * (j v).inv
  have l : Link H t V j D K rat :=
    link p ho hc hQ hq st t hf hb (fun _ => 1) (IsLocallyConstant.const _) act hs hm V hv j D K
      one (Eventually.of_forall ij) mem hk
  have hr : rat = fun x => ∃ y, Descent σ y ∧ ∀ v i k, (x v).val.val i k = coeV (V v) (y i k) := by
    funext x
    simp only [rat,des,ji,jv,one_mul,mul_one]
    exact propext (exists_congr fun y => and_congr_right fun _ => forall_congr' fun v =>
      ⟨fun h i j => congrArg (fun z => z i j) h, Matrix.ext⟩)
  rw [hr] at l
  exact l
#print axioms quasiLink
end LiuGlobalTransfer.Form
