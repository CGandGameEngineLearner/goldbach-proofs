import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Covariant

namespace ConstantTerm
open GlobalEis Unfold
open scoped Classical
noncomputable section

lemma mean_const {I : Type} [Finite I] [Nonempty I] (c : ℂ) : mean (fun _ : I => c) = c := by
  let := Fintype.ofFinite I
  rw [mean,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma swap {I T : Type} [Finite I] [Finite T] (a : I → T → ℂ) :
    mean (fun i => mean (a i)) = mean (fun t => mean (fun i => a i t)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite T
  simp only [mean,tsum_fintype,← Finset.mul_sum]
  rw [Finset.sum_comm,mul_left_comm]

lemma rectangle {I T : Type} [Finite I] [Finite T] [Nonempty I] [Nonempty T]
    (a : I → T → ℂ) {c d : ℂ} (h : ∀ i, mean (a i) = c)
    (k : ∀ t, mean (fun i => a i t) = d) : c = d := by
  have he := swap a
  simp only [h,k,mean_const] at he
  exact he

variable {G : Type} [Group G] {N V P K Γ : Subgroup G} {f : G → ℂ}

def Abel (N : Subgroup G) := ∀ a b : N, a*b = b*a

lemma Abel.comm (h : Abel N) {a b : G} (ha : a ∈ N) (hb : b ∈ N) : a*b = b*a :=
  congrArg Subtype.val (h ⟨a,ha⟩ ⟨b,hb⟩)

lemma Abel.down (h : Abel N) (hv : V ≤ N) : Abel V :=
  fun x y => Subtype.ext (h.comm (hv x.property) (hv y.property))

structure Periodic (Γ K N : Subgroup G) (f : G → ℂ) : Prop where
  rat : ∀ a ∈ Γ, a ∈ N → ∀ x, f (a*x) = f x
  right : ∀ k ∈ K, ∀ x, f (x*k) = f x

lemma Periodic.sub (F : Periodic Γ K N f) (hv : V ≤ N) : Periodic Γ K V f :=
  ⟨fun a ha hn => F.rat a ha (hv hn),F.right⟩

lemma mean_shift (hc : Abel N) (F : Periodic Γ K N f) (g : G) {a : G} (ha : a ∈ N) :
    mean (fun j : J Γ K N g => f (a * (j.out.val*g))) = ct Γ N K f g :=
  congrArg ((Nat.card (J Γ K N g) : ℂ)⁻¹ * ·) (avg_shift hc F.rat F.right g ⟨a,ha⟩)

lemma ct_eq {g y : G} {b : G → ℂ} (he : lattice K N g = lattice K N y)
    (hv : ∀ n : N, f (n.val*g) = b (n.val*y)) : ct Γ N K f g = ct Γ N K b y := by
  change mean (fun i : N ⧸ (rats Γ N ⊔ lattice K N g) => f (i.out.val*g)) = _
  rw [he]
  exact congrArg mean (funext fun i => hv i.out)

lemma lattice_left {a : G} (ha : ∀ v ∈ V, v*a = a*v) (g : G) :
    lattice K V (a*g) = lattice K V g := by
  ext v
  rw [lattice_mem,lattice_mem,show (a*g)⁻¹*v.val*(a*g) = g⁻¹*v.val*g by
    rw [mul_assoc _ v.val,← mul_assoc v.val,ha _ v.property]; group]

lemma ct_right (hr : ∀ k ∈ K, ∀ x, f (x*k) = f x) (k : G) (hk : k ∈ K) (g : G) :
    ct Γ N K f (g*k) = ct Γ N K f g := by
  apply ct_eq
  · ext v
    rw [lattice_mem,lattice_mem,show (g*k)⁻¹*v.val*(g*k) = k⁻¹*(g⁻¹*v.val*g)*k by group]
    exact ⟨fun he => by
      have e := K.mul_mem (K.mul_mem hk he) (K.inv_mem hk)
      rwa [show k * (k⁻¹ * (g⁻¹ * v.val * g) * k) * k⁻¹ = g⁻¹ * v.val * g by group] at e,
      fun he => K.mul_mem (K.mul_mem (K.inv_mem hk) he) hk⟩
  intro n
  rw [← mul_assoc,hr _ hk]

lemma ct_inv (hc : Abel N) (F : Periodic Γ K N f) {a : G} (ha : a ∈ N) (g : G) :
    ct Γ N K f (a*g) = ct Γ N K f g := by
  rw [← mean_shift hc F g ha]
  have e := lattice_left (K := K) (V := N) (fun v hv => hc.comm hv ha) g
  change mean (fun i : N ⧸ (rats Γ N ⊔ lattice K N (a*g)) => f (i.out.val*(a*g))) = _
  rw [e]
  apply congrArg mean
  funext i
  rw [← mul_assoc,hc.comm i.out.property ha,mul_assoc]
  rfl

lemma ct_period (hc : Abel N) (F : Periodic Γ K N f) (hv : V ≤ N) :
    Periodic Γ K N (ct Γ V K f) := by
  refine ⟨?_,ct_right F.right⟩
  intro a ha hn g
  apply ct_eq (lattice_left (fun v h => hc.comm (hv h) hn) g)
  intro n
  rw [← mul_assoc,hc.comm (hv n.property) hn,mul_assoc,F.rat _ ha hn]

lemma reduce_avg (hc : Abel N) (F : Periodic Γ K N f) (hv : V ≤ N) (g : G)
    [Finite (J Γ K N g)] [Finite (J Γ K V g)] :
    ct Γ N K (ct Γ V K f) g = ct Γ N K f g := by
  have e (i : J Γ K N g) : ct Γ V K f (i.out.val*g) =
      mean (fun j : J Γ K V g => f (j.out.val*(i.out.val*g))) := by
    change mean (fun j : V ⧸ (rats Γ V ⊔ lattice K V (i.out.val*g)) =>
      f (j.out.val*(i.out.val*g))) = _
    rw [lattice_left (fun _ h => hc.comm (hv h) i.out.property)]
    rfl
  unfold ct at *
  simp only [e]
  rw [swap (fun (i : J Γ K N g) (j : J Γ K V g) => f (j.out.val*(i.out.val*g)))]
  exact (congrArg mean (funext fun j => mean_shift hc F g (hv j.out.property))).trans
    (mean_const (I := J Γ K V g) _)

lemma commute_avg (hc : Abel N) (F : Periodic Γ K N f) (a : G)
    (ha : ∀ b ∈ N, ∀ y, f (b*(a*y)) = f (a*(b*y)))
    (g : G) [Finite (J Γ K N g)] [Finite (J Γ K N (a*g))] :
    ct Γ N K f (a*g) = mean (fun i : J Γ K N g => f (a*(i.out.val*g))) := by
  have F' : Periodic Γ K N (fun y => f (a*y)) := by
    refine ⟨fun b hb hn x => ?_,fun k hk x => ?_⟩
    · rw [← ha b hn,F.rat _ hb hn]
    · rw [← mul_assoc,F.right k hk]
  apply rectangle (fun (i : J Γ K N g) (j : J Γ K N (a*g)) =>
    f (i.out.val * (j.out.val * (a*g))))
  · exact fun i => mean_shift hc F _ i.out.property
  intro j
  refine Eq.trans (congrArg mean (funext fun i => ?_)) (mean_shift hc F' g j.out.property)
  change f _ = f (a * (j.out.val * (i.out.val * g)))
  rw [← mul_assoc,hc.comm i.out.property j.out.property,
    ha _ (N.mul_mem j.out.property i.out.property),mul_assoc]

end
end ConstantTerm