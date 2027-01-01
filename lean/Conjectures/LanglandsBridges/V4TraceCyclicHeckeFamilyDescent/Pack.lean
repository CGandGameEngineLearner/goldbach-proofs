import Conjectures.LanglandsBridges.V2RegularTraceSupport
import Conjectures.LanglandsBridges.V4TraceCyclicHeckeFamilyDescent.Cycle
namespace CH
variable {k P : Type} [Field k] [Fintype P] {m n : ℕ}
abbrev V (m n : ℕ) := Fin m → Fin n
def pack (e : Equiv.Perm (Fin m)) (b : Matrix P P k)
    (F : Fin m → Matrix (Fin n) (Fin n) k) : Matrix (P × V m n) (P × V m n) k :=
  Matrix.of fun u v => b u.1 v.1 * ∏ i, F i (u.2 i) (v.2 (e i))

theorem packMul (e f : Equiv.Perm (Fin m)) (b c : Matrix P P k)
    (F H : Fin m → Matrix (Fin n) (Fin n) k) :
    pack e b F * pack f c H = pack (e.trans f) (b*c) (fun i => F i * H (e i)) := by
  ext ⟨p,u⟩ ⟨q,v⟩
  simp only [pack,Matrix.mul_apply,Matrix.of_apply,Equiv.trans_apply,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.prod_sum, Finset.mul_sum]
  let a : V m n ≃ V m n := Equiv.arrowCongr e.symm (Equiv.refl _)
  apply Fintype.sum_equiv a
  intro x
  have he (i) : a x i = x (e i) := rfl
  simp only [he,Finset.prod_mul_distrib]
  rw [← Equiv.prod_comp e (fun i => H i (x i) (v (f i)))]
  ring

theorem packOne [DecidableEq P] : pack (Equiv.refl (Fin m)) (1 : Matrix P P k)
    (fun _ => (1 : Matrix (Fin n) (Fin n) k)) = 1 := by
  ext ⟨p,u⟩ ⟨q,v⟩
  simp only [pack,Matrix.of_apply,Matrix.one_apply,Equiv.refl_apply,Prod.mk.injEq]
  by_cases hp : p = q
  · by_cases he : u = v
    · simp [hp,he]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
      simp [he]
  · simp [hp]
theorem packTrace (e : Equiv.Perm (Fin m)) (b : Matrix P P k)
    (F : Fin m → Matrix (Fin n) (Fin n) k) :
    (pack e b F).trace = b.trace * (∑ v : V m n, ∏ i, F i (v i) (v (e i))) := by
  simp only [pack,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem bt {U : Type} [Fintype U] (b : Matrix P P k) (B : Matrix U U k) :
    (Matrix.fromBlocks b 0 0 B).trace = b.trace + B.trace := by
  simp [Matrix.trace,Fintype.sum_sum_type]

end CH

set_option maxHeartbeats 400000 in
theorem CH.blocks : (by
  classical
  exact
    ∀ (k Z P X : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group Z] [Group P] [Fintype P] (π : Z →* P) (α : MulAut Z) (β : MulAut P)
      (d n : ℕ) (ρ : Fin (d+1) → Z →* Matrix (Fin n) (Fin n) k)
      (D : Fin (d+1) → Matrix (Fin n) (Fin n) k),
    let rot := finRotate (d+1)
    let J := Fin (d+1) → Fin n
    let I := P ⊕ (P × J)
    let M := Matrix I I k
    let N := Matrix P P k
    let reg := fun z : Z => Matrix.of fun i j : P => if i = π z * j then (1 : k) else 0
    let B₀ : N := Matrix.of fun i j => if i = β.symm j then (1 : k) else 0
    let L := fun b : N => (Matrix.fromBlocks b 0 0 0 : M)
    let C := fun b : N => (Matrix.fromBlocks 0 0 0 (Matrix.of fun u v : P × J =>
      b u.1 v.1 * ∏ i, D i (u.2 i) (v.2 (rot i))) : M)
    let R := fun z : Z => (Matrix.fromBlocks (reg z) 0 0 (Matrix.of fun u v : P × J =>
      reg z u.1 v.1 * ∏ i, ρ i z (u.2 i) (v.2 i)) : M)
    let test := fun b : N => ∀ z, b * reg (α z) = reg z * b
    let datum := fun b : M => ∀ z, b * R (α z) = R z * b
    let coeff := fun b : M => fun z => Matrix.trace (R z * b)
    let mon := fun z => (List.ofFn fun i : Fin (d+1) => ρ i z * D i).prod
    let δ := (List.ofFn D).prod
    Function.Surjective π → (∀ z, π (α z) = β (π z)) →
    (∀ t ∈ π.ker, ∃ s ∈ π.ker, α s * s⁻¹ = t) →
    (∀ i z, D i * ρ (rot i) (α z) = ρ i z * D i) →
    (∃ r : Z →* M, ∀ z, r z = R z) ∧ test B₀ ∧
    (∀ b, test b → datum (L b) ∧ datum (C b) ∧
      ∀ z, coeff (C b) z = coeff (L b) z * Matrix.trace (mon z)) ∧
    coeff (C B₀) = Matrix.trace δ • coeff (L B₀)) := by
  classical
  intro k Z P X _ _ _ _ _ _ π α β d n ρ D rot J I M N reg B₀ L C R test datum coeff mon δ hπ he hs hd
  dsimp only [M,N,I,J] at *
  have hreg (z t : Z) : reg z * reg t = reg (z*t) := by
    ext i j
    simp [Matrix.mul_apply,reg,mul_ite,mul_assoc]
  have hret (z : Z) : reg z * B₀ = Matrix.of fun i j : P =>
      if i = π z * β.symm j then (1:k) else 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [reg,B₀,mul_ite]
  have hb : test B₀ := by
    intro z
    rw [hret]
    ext i j
    rw [Matrix.mul_apply]
    simp [reg,B₀,mul_ite,he]
  have h1 : reg 1 = 1 := by ext; simp [reg,Matrix.one_apply]
  let idp := Equiv.refl (Fin (d+1))
  have rr (z : Z) : R z = Matrix.fromBlocks (reg z) 0 0
      (CH.pack idp (reg z) (fun i => ρ i z)) := rfl
  have cc (b : Matrix P P k) : C b = Matrix.fromBlocks 0 0 0 (CH.pack rot b D) := rfl
  have r1 : R 1 = 1 := by
    rw [rr,h1]
    simp only [map_one,idp,CH.packOne,Matrix.fromBlocks_one]
  have rm (z t : Z) : R (z*t) = R z * R t := by
    rw [rr,rr z,rr t,Matrix.fromBlocks_multiply,CH.packMul,hreg]
    simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,map_mul,idp,Equiv.refl_apply] <;> try rfl
  let r : Z →* M := ⟨⟨R,r1⟩,rm⟩
  have cl (b : Matrix P P k) (z : Z) : coeff (L b) z = (reg z * b).trace := by
    unfold coeff L
    rw [rr,Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,CH.bt,Matrix.trace_zero]
  have part (b : Matrix P P k) (ht : test b) : datum (L b) ∧ datum (C b) ∧
      ∀ z, coeff (C b) z = coeff (L b) z * Matrix.trace (mon z) := by
    refine ⟨?_,?_,?_⟩
    · intro z
      unfold L
      rw [rr,rr z,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,ht z]
      simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
    · intro z
      rw [cc,rr,rr z,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,CH.packMul,
        CH.packMul,ht z]
      simp only [idp,Equiv.refl_apply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,hd] <;> try rfl
    · intro z
      rw [cl]
      unfold coeff mon
      rw [rr,cc,Matrix.fromBlocks_multiply,CH.cycle]
      simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,CH.packMul,CH.bt]
      simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.trace_zero,CH.packTrace,
        idp,Equiv.refl_apply,Equiv.trans_apply] <;> try rfl
  refine ⟨⟨r,fun _ => rfl⟩,hb,part,?_⟩
  have hi (b : M) (hu : datum b) (t : Z) : coeff b (α t * t⁻¹) = coeff b 1 := by
    unfold coeff
    rw [rm,Matrix.trace_mul_cycle,hu,Matrix.trace_mul_comm,← mul_assoc,← rm,inv_mul_cancel,r1,one_mul]
  have hor := Conjectures.LanglandsBridges.V2RegularTraceSupport Z P k π α β hπ he hs
  funext z
  rw [Pi.smul_apply,smul_eq_mul]
  obtain ⟨hL,hC,hmon⟩ := part B₀ hb
  by_cases ho : z ∈ Set.range (fun t => α t * t⁻¹)
  · obtain ⟨t,rfl⟩ := ho
    rw [hi _ hL,hi _ hC,hmon]
    simp [mon,δ,mul_comm]
  · have hz : coeff (L B₀) z = 0 := by
      rw [cl,hret,(hor.2 z).2,if_neg ho]
    rw [hmon,hz,zero_mul,mul_zero]
