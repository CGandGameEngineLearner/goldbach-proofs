import Conjectures.LanglandsBridges.BridgeV2LeviCoverHeckeTransport
namespace V1Assembly.TraceRoute
open Conjectures.LanglandsBridges
set_option maxHeartbeats 3000000
variable {I E H : Type} [Fintype I] [Group E] [Group H] {G : I → Type} [∀ i, Group (G i)]
    {p : E →* (∀ i, G i)} {π : E →* H} {χ : E →* ℂˣ} {f : ∀ i, G i → ℂ}
    {J : Subgroup H}

def CoverTest (p : E →* (∀ i, G i)) (π : E →* H) (χ : E →* ℂˣ)
    (f : ∀ i, G i → ℂ) (J : Subgroup H) {m : ℕ} (s : Fin m → H) (b : ℂ) : Prop :=
  ∃ (L : Subgroup E) (K : Subgroup L) (D : ∀ i, Subgroup (G i))
    (A : Type) (_ : CommGroup A) (deg : L →* A) (g : L)
    (n : I → ℕ) (r : ∀ i, Fin (n i) → G i) (c : I → ℂ),
    let q := π.comp L.subtype
    let a := p.comp L.subtype
    let M := K.map q
    M ≤ J ∧ (∀ k ∈ K, χ k.val = 1 ∧ ∀ i, a k i ∈ D i) ∧ K ≤ deg.ker ∧
    (∀ x, deg x = 1 → q x ∈ M → x ∈ K) ∧
    (∀ x, deg x = 1 → (∀ i, a x i ∈ D i) → x ∈ K) ∧
    (∀ l : ∀ i, G i, (∀ i, l i ∈ D i) →
      ∃ k ∈ K, ∀ i, (a g i)⁻¹ * ((a k i)⁻¹ * l i) * a g i ∈ D i) ∧
    (∀ i x, x ∈ DoubleCoset.doubleCoset (a g i) (D i) (D i) ↔
      ∃ j, (r i j)⁻¹*x ∈ D i) ∧
    (∀ i j k, (r i j)⁻¹*r i k ∈ D i → j = k) ∧
    (∀ x, x ∈ DoubleCoset.doubleCoset (q g) M M ↔ ∃ j, (s j)⁻¹*x ∈ M) ∧
    (∀ j k, (s j)⁻¹*s k ∈ M → j = k) ∧
    (∀ i, ∀ d ∈ D i, ∀ x, f i (x*d) = f i x) ∧
    (∀ i x, ∑ j, f i (x * r i j) = c i * f i x) ∧
    b = (χ g.val : ℂ) * ∏ i, c i

theorem CoverTest.transfer {m : ℕ} {s : Fin m → H} {b : ℂ}
    (data : CoverTest p π χ f J s b) {y : H → ℂ}
    (fix : ∀ k ∈ J, ∀ x, y (x*k) = y x)
    (pull : ∀ x, y (π x) = (χ x : ℂ) * ∏ i, f i (p x i))
    (onto : Function.Surjective π) :
    ∀ x, ∑ j, y (x*s j) = b * y x := by
  classical
  obtain ⟨L,K,D,A,_,deg,g,n,r,c,inc,ki,kd,up,down,lift,rc,ri,sc,si,inv,eig,rfl⟩ := data
  obtain ⟨e,t,mem,rep,_,_,_,sum⟩ :=
    BridgeV2LeviCoverHeckeTransport I L H A G K (K.map (π.comp L.subtype)) D
      (π.comp L.subtype) (p.comp L.subtype) deg g rfl (fun k hk => (ki k hk).2)
      kd up down lift n r m s rc ri sc si
  rintro x
  obtain ⟨w,rfl⟩ := onto x
  rw [← sum y (fun k hk => fix k (inc hk))]
  have term (j : ∀ i, Fin (n i)) :
      y (π w * π (t j).val) =
        ((χ w : ℂ) * (χ g.val : ℂ)) * ∏ i, f i (p w i * r i (j i)) := by
    have hg : χ (t j).val = χ g.val := by
      obtain ⟨a,ha,b,hb,e⟩ := DoubleCoset.mem_doubleCoset.mp (mem j).1
      rw [e,Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul,(ki a ha).1,(ki b hb).1,one_mul,mul_one]
    rw [← map_mul,pull,map_mul χ,hg,Units.val_mul,map_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simpa only [Pi.mul_apply,MonoidHom.comp_apply,Subgroup.subtype_apply,mul_assoc,mul_inv_cancel_left] using
      inv i _ (rep j i) (p w i * r i (j i))
  change ∑ j, y (π w * π (t j).val) = _
  simp_rw [term]
  rw [← Finset.mul_sum,pull]
  have prod : (∑ j : ∀ i, Fin (n i), ∏ i, f i (p w i * r i (j i))) =
      ∏ i, ∑ l, f i (p w i * r i l) := by
    rw [Fintype.prod_sum]
  rw [prod]
  simp_rw [eig]
  rw [Finset.prod_mul_distrib]
  ring
#print axioms CoverTest.transfer
end V1Assembly.TraceRoute
