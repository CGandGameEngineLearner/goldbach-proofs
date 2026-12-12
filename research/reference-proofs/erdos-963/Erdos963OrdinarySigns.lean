import Erdos963SixtyFour

/-!
# Ordinary dissociation of four positive or five positive odd integers

The coefficient test below identifies a dissociated indexed tuple with a finite
set having pairwise distinct subset sums. Four ordered positive entries can
collide only in one of six ways. For five odd entries, every signed relation
has even support, and the only possible collision uses four of the entries.

The nine private lemmas in each sign classification split the first two
coefficients. Each leaf is either an integer parity computation or a consequence
of the linear relation and strict order. The hypotheses follow the ordinary
dissociation argument in Plasma's Erdős 963 proof sketch, under “The odd-slice
reduction and low dimensions”.
-/

open Erdos963SixtyFour

namespace Erdos963OrdinarySmall

def Independent {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) →
    (∑ i, c i * v i) = 0 → ∀ i, c i = 0

theorem extract {n : ℕ} {A : Finset ℤ} {v : Fin n → ℤ}
    (hv : StrictMono v) (hin : ∀ i, v i ∈ A) (h : Independent v) : HasSubset A n := by
  classical
  let B := Finset.univ.image v
  refine ⟨B,?_,by simp [B,Finset.card_image_of_injective _ hv.injective],?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hin i
  · intro S hS T hT he
    obtain ⟨s,_,rfl⟩ := Finset.subset_image_iff.mp (show S ⊆ Finset.univ.image v from hS)
    obtain ⟨t,_,rfl⟩ := Finset.subset_image_iff.mp (show T ⊆ Finset.univ.image v from hT)
    have eq : (∑ i ∈ s, v i) = ∑ i ∈ t, v i := by
      simpa only [Finset.sum_image hv.injective.injOn] using he
    let c (i : Fin n) : ℤ := (if i∈s then 1 else 0)-(if i∈t then 1 else 0)
    have hc (i : Fin n) : c i = -1 ∨ c i=0 ∨ c i=1 := by
      by_cases a : i∈s <;> by_cases b : i∈t <;> simp [c,a,b]
    have w (D : Finset (Fin n)) : (∑ i : Fin n, if i∈D then v i else 0) = ∑ i ∈ D, v i := by
      rw [← Finset.sum_filter]; simp
    have hsum : (∑ i, c i*v i)=0 := by
      simp only [c,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,w,eq,sub_self]
    have hc0 := h c hc hsum
    have heq : s=t := by
      ext i
      have t0 := hc0 i
      by_cases a : i∈s <;> by_cases b : i∈t <;> simp [c,a,b] at t0 ⊢
    rw [heq]

def Clash (a b c d : ℤ) : Prop := a+d=b+c ∨ d=a+b+c

def FourClash (a b c d : ℤ) : Prop :=
  Clash a b c d ∨ c=a+b ∨ d=a+b ∨ d=a+c ∨ d=b+c


end Erdos963OrdinarySmall

namespace Erdos963OrdinarySmall
private theorem class4_0 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (avoid : ¬ FourClash a b c d) {c2 c3 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : ((-1:ℤ)*a + ((-1:ℤ)*b + (c2*c + c3*d)))=0) : (-1:ℤ)=0 ∧ (-1:ℤ)=0 ∧ c2=0 ∧ c3=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inl (Or.inr (by linarith only [he]))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inr (Or.inr (Or.inl (by linarith only [he])))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inr (Or.inl (by linarith only [he]))
  · exfalso; linarith only [p, ab, bc, cd, he]
private theorem class4_1 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (avoid : ¬ FourClash a b c d) {c2 c3 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : ((-1:ℤ)*a + ((0:ℤ)*b + (c2*c + c3*d)))=0) : (-1:ℤ)=0 ∧ (0:ℤ)=0 ∧ c2=0 ∧ c3=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [he]))))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
private theorem class4_2 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (avoid : ¬ FourClash a b c d) {c2 c3 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : ((-1:ℤ)*a + ((1:ℤ)*b + (c2*c + c3*d)))=0) : (-1:ℤ)=0 ∧ (1:ℤ)=0 ∧ c2=0 ∧ c3=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inl (Or.inl (by linarith only [he]))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
private theorem class4_3 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (avoid : ¬ FourClash a b c d) {c2 c3 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : ((0:ℤ)*a + ((-1:ℤ)*b + (c2*c + c3*d)))=0) : (0:ℤ)=0 ∧ (-1:ℤ)=0 ∧ c2=0 ∧ c3=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [he]))))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
private theorem class4_4 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (_avoid : ¬ FourClash a b c d) {c2 c3 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : ((0:ℤ)*a + ((0:ℤ)*b + (c2*c + c3*d)))=0) : (0:ℤ)=0 ∧ (0:ℤ)=0 ∧ c2=0 ∧ c3=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · simp
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
private theorem class4_5 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (avoid : ¬ FourClash a b c d) {c2 c3 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : ((0:ℤ)*a + ((1:ℤ)*b + (c2*c + c3*d)))=0) : (0:ℤ)=0 ∧ (1:ℤ)=0 ∧ c2=0 ∧ c3=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [he]))))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
private theorem class4_6 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (avoid : ¬ FourClash a b c d) {c2 c3 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : ((1:ℤ)*a + ((-1:ℤ)*b + (c2*c + c3*d)))=0) : (1:ℤ)=0 ∧ (-1:ℤ)=0 ∧ c2=0 ∧ c3=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inl (Or.inl (by linarith only [he]))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
private theorem class4_7 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (avoid : ¬ FourClash a b c d) {c2 c3 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : ((1:ℤ)*a + ((0:ℤ)*b + (c2*c + c3*d)))=0) : (1:ℤ)=0 ∧ (0:ℤ)=0 ∧ c2=0 ∧ c3=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [he]))))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
private theorem class4_8 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (avoid : ¬ FourClash a b c d) {c2 c3 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : ((1:ℤ)*a + ((1:ℤ)*b + (c2*c + c3*d)))=0) : (1:ℤ)=0 ∧ (1:ℤ)=0 ∧ c2=0 ∧ c3=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inr (Or.inl (by linarith only [he]))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inr (Or.inr (Or.inl (by linarith only [he])))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; apply avoid; exact Or.inl (Or.inr (by linarith only [he]))
  · exfalso; linarith only [p, ab, bc, cd, he]
  · exfalso; linarith only [p, ab, bc, cd, he]
private theorem class4 {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (avoid : ¬ FourClash a b c d) {c0 c1 c2 c3 : ℤ} (s0 : (c0 = -1 ∨ c0 = 0 ∨ c0 = 1)) (s1 : (c1 = -1 ∨ c1 = 0 ∨ c1 = 1)) (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (he : (c0*a + (c1*b + (c2*c + c3*d)))=0) : c0=0 ∧ c1=0 ∧ c2=0 ∧ c3=0 := by
  rcases s0 with rfl|rfl|rfl <;> rcases s1 with rfl|rfl|rfl
  · exact class4_0 p ab bc cd avoid s2 s3 he
  · exact class4_1 p ab bc cd avoid s2 s3 he
  · exact class4_2 p ab bc cd avoid s2 s3 he
  · exact class4_3 p ab bc cd avoid s2 s3 he
  · exact class4_4 p ab bc cd avoid s2 s3 he
  · exact class4_5 p ab bc cd avoid s2 s3 he
  · exact class4_6 p ab bc cd avoid s2 s3 he
  · exact class4_7 p ab bc cd avoid s2 s3 he
  · exact class4_8 p ab bc cd avoid s2 s3 he
theorem four_independent {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d)  (avoid : ¬ FourClash a b c d) : Independent ![a,b,c,d] := by
  intro f hf he
  simp [Fin.sum_univ_succ] at he
  change (f 0*a + (f 1*b + (f 2*c + f 3*d)))=0 at he
  have zeros := class4 p ab bc cd avoid (hf 0) (hf 1) (hf 2) (hf 3) he
  intro i
  fin_cases i <;> tauto
end Erdos963OrdinarySmall

namespace Erdos963OrdinarySmall
private theorem class5_0 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (avoid0 : ¬Clash a b c d) (avoid1 : ¬Clash a b c e) (avoid2 : ¬Clash a b d e) (_avoid3 : ¬Clash a c d e) (_avoid4 : ¬Clash b c d e) {c2 c3 c4 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ ((-1:ℤ) + ((-1:ℤ) + (c2 + (c3 + c4))))) (he : ((-1:ℤ)*a + ((-1:ℤ)*b + (c2*c + (c3*d + c4*e))))=0) : (-1:ℤ)=0 ∧ (-1:ℤ)=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl <;> rcases s4 with rfl|rfl|rfl
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid1; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; apply avoid0; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid2; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
private theorem class5_1 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (_avoid0 : ¬Clash a b c d) (_avoid1 : ¬Clash a b c e) (_avoid2 : ¬Clash a b d e) (avoid3 : ¬Clash a c d e) (_avoid4 : ¬Clash b c d e) {c2 c3 c4 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ ((-1:ℤ) + ((0:ℤ) + (c2 + (c3 + c4))))) (he : ((-1:ℤ)*a + ((0:ℤ)*b + (c2*c + (c3*d + c4*e))))=0) : (-1:ℤ)=0 ∧ (0:ℤ)=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl <;> rcases s4 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid3; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid3; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
private theorem class5_2 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (avoid0 : ¬Clash a b c d) (avoid1 : ¬Clash a b c e) (avoid2 : ¬Clash a b d e) (_avoid3 : ¬Clash a c d e) (_avoid4 : ¬Clash b c d e) {c2 c3 c4 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ ((-1:ℤ) + ((1:ℤ) + (c2 + (c3 + c4))))) (he : ((-1:ℤ)*a + ((1:ℤ)*b + (c2*c + (c3*d + c4*e))))=0) : (-1:ℤ)=0 ∧ (1:ℤ)=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl <;> rcases s4 with rfl|rfl|rfl
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid2; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid0; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; apply avoid1; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
private theorem class5_3 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (_avoid0 : ¬Clash a b c d) (_avoid1 : ¬Clash a b c e) (_avoid2 : ¬Clash a b d e) (_avoid3 : ¬Clash a c d e) (avoid4 : ¬Clash b c d e) {c2 c3 c4 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ ((0:ℤ) + ((-1:ℤ) + (c2 + (c3 + c4))))) (he : ((0:ℤ)*a + ((-1:ℤ)*b + (c2*c + (c3*d + c4*e))))=0) : (0:ℤ)=0 ∧ (-1:ℤ)=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl <;> rcases s4 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid4; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid4; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
private theorem class5_4 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (_avoid0 : ¬Clash a b c d) (_avoid1 : ¬Clash a b c e) (_avoid2 : ¬Clash a b d e) (_avoid3 : ¬Clash a c d e) (_avoid4 : ¬Clash b c d e) {c2 c3 c4 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ ((0:ℤ) + ((0:ℤ) + (c2 + (c3 + c4))))) (he : ((0:ℤ)*a + ((0:ℤ)*b + (c2*c + (c3*d + c4*e))))=0) : (0:ℤ)=0 ∧ (0:ℤ)=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl <;> rcases s4 with rfl|rfl|rfl
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · simp
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
private theorem class5_5 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (_avoid0 : ¬Clash a b c d) (_avoid1 : ¬Clash a b c e) (_avoid2 : ¬Clash a b d e) (_avoid3 : ¬Clash a c d e) (avoid4 : ¬Clash b c d e) {c2 c3 c4 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ ((0:ℤ) + ((1:ℤ) + (c2 + (c3 + c4))))) (he : ((0:ℤ)*a + ((1:ℤ)*b + (c2*c + (c3*d + c4*e))))=0) : (0:ℤ)=0 ∧ (1:ℤ)=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl <;> rcases s4 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid4; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid4; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
private theorem class5_6 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (avoid0 : ¬Clash a b c d) (avoid1 : ¬Clash a b c e) (avoid2 : ¬Clash a b d e) (_avoid3 : ¬Clash a c d e) (_avoid4 : ¬Clash b c d e) {c2 c3 c4 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ ((1:ℤ) + ((-1:ℤ) + (c2 + (c3 + c4))))) (he : ((1:ℤ)*a + ((-1:ℤ)*b + (c2*c + (c3*d + c4*e))))=0) : (1:ℤ)=0 ∧ (-1:ℤ)=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl <;> rcases s4 with rfl|rfl|rfl
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid1; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; apply avoid0; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid2; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
private theorem class5_7 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (_avoid0 : ¬Clash a b c d) (_avoid1 : ¬Clash a b c e) (_avoid2 : ¬Clash a b d e) (avoid3 : ¬Clash a c d e) (_avoid4 : ¬Clash b c d e) {c2 c3 c4 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ ((1:ℤ) + ((0:ℤ) + (c2 + (c3 + c4))))) (he : ((1:ℤ)*a + ((0:ℤ)*b + (c2*c + (c3*d + c4*e))))=0) : (1:ℤ)=0 ∧ (0:ℤ)=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl <;> rcases s4 with rfl|rfl|rfl
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid3; exact Or.inl (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid3; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
private theorem class5_8 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (avoid0 : ¬Clash a b c d) (avoid1 : ¬Clash a b c e) (avoid2 : ¬Clash a b d e) (_avoid3 : ¬Clash a c d e) (_avoid4 : ¬Clash b c d e) {c2 c3 c4 : ℤ} (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ ((1:ℤ) + ((1:ℤ) + (c2 + (c3 + c4))))) (he : ((1:ℤ)*a + ((1:ℤ)*b + (c2*c + (c3*d + c4*e))))=0) : (1:ℤ)=0 ∧ (1:ℤ)=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s2 with rfl|rfl|rfl <;> rcases s3 with rfl|rfl|rfl <;> rcases s4 with rfl|rfl|rfl
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid2; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; apply avoid0; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; apply avoid1; exact Or.inr (by linarith only [he])
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
  · exfalso; linarith only [p, ab, bc, cd, de, he]
  · norm_num at hp
private theorem class5 {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (avoid0 : ¬Clash a b c d) (avoid1 : ¬Clash a b c e) (avoid2 : ¬Clash a b d e) (avoid3 : ¬Clash a c d e) (avoid4 : ¬Clash b c d e) {c0 c1 c2 c3 c4 : ℤ} (s0 : (c0 = -1 ∨ c0 = 0 ∨ c0 = 1)) (s1 : (c1 = -1 ∨ c1 = 0 ∨ c1 = 1)) (s2 : (c2 = -1 ∨ c2 = 0 ∨ c2 = 1)) (s3 : (c3 = -1 ∨ c3 = 0 ∨ c3 = 1)) (s4 : (c4 = -1 ∨ c4 = 0 ∨ c4 = 1)) (hp : (2:ℤ) ∣ (c0 + (c1 + (c2 + (c3 + c4))))) (he : (c0*a + (c1*b + (c2*c + (c3*d + c4*e))))=0) : c0=0 ∧ c1=0 ∧ c2=0 ∧ c3=0 ∧ c4=0 := by
  rcases s0 with rfl|rfl|rfl <;> rcases s1 with rfl|rfl|rfl
  · exact class5_0 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 s2 s3 s4 hp he
  · exact class5_1 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 s2 s3 s4 hp he
  · exact class5_2 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 s2 s3 s4 hp he
  · exact class5_3 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 s2 s3 s4 hp he
  · exact class5_4 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 s2 s3 s4 hp he
  · exact class5_5 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 s2 s3 s4 hp he
  · exact class5_6 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 s2 s3 s4 hp he
  · exact class5_7 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 s2 s3 s4 hp he
  · exact class5_8 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 s2 s3 s4 hp he
theorem odd_five_clear {a b c d e : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (oa : ¬(2:ℤ)∣a) (ob : ¬(2:ℤ)∣b) (oc : ¬(2:ℤ)∣c) (od : ¬(2:ℤ)∣d) (oe : ¬(2:ℤ)∣e) (avoid0 : ¬Clash a b c d) (avoid1 : ¬Clash a b c e) (avoid2 : ¬Clash a b d e) (avoid3 : ¬Clash a c d e) (avoid4 : ¬Clash b c d e) : Independent ![a,b,c,d,e] := by
  intro f hf he
  simp [Fin.sum_univ_succ] at he
  change (f 0*a + (f 1*b + (f 2*c + (f 3*d + f 4*e))))=0 at he
  obtain ⟨ua,parity_a⟩ : (2:ℤ) ∣ a-1 := by omega
  obtain ⟨ub,parity_b⟩ : (2:ℤ) ∣ b-1 := by omega
  obtain ⟨uc,parity_c⟩ : (2:ℤ) ∣ c-1 := by omega
  obtain ⟨ud,parity_d⟩ : (2:ℤ) ∣ d-1 := by omega
  obtain ⟨ue,parity_e⟩ : (2:ℤ) ∣ e-1 := by omega
  have hp : (2:ℤ) ∣ (f 0 + (f 1 + (f 2 + (f 3 + f 4)))) := by
    refine ⟨-((f 0*ua + (f 1*ub + (f 2*uc + (f 3*ud + f 4*ue))))), ?_⟩
    linear_combination he - f 0*parity_a - f 1*parity_b - f 2*parity_c - f 3*parity_d - f 4*parity_e
  have zeros := class5 p ab bc cd de avoid0 avoid1 avoid2 avoid3 avoid4 (hf 0) (hf 1) (hf 2) (hf 3) (hf 4) hp he
  intro i
  fin_cases i <;> tauto
end Erdos963OrdinarySmall

#print axioms Erdos963OrdinarySmall.extract
#print axioms Erdos963OrdinarySmall.four_independent
#print axioms Erdos963OrdinarySmall.odd_five_clear
