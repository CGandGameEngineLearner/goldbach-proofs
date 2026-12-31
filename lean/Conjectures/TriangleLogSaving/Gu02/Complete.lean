import Conjectures.TriangleLogSaving.Gu02.Harvest
import Conjectures.TriangleLogSaving.Gu02.Side
import Conjectures.TriangleLogSaving.Gu02.Hits
import Conjectures.TriangleLogSaving.Gu02.Stages
import Conjectures.TriangleLogSaving.Gu02.Fields
import Conjectures.TriangleLogSaving.Gu02.Need

open Finset Filter
open scoped Classical
noncomputable section
namespace ShiftR

def Claim (β : ℝ) (k m h n d e : ℕ) :=
  let rough := fun a : ℕ => Real.rpow (k : ℝ) β < Real.log a.minFac
  ∃ A B C X : Finset ℕ, ∃ b : ℕ,
    h < 2*b ∧ 10*b ≤ 7*h ∧ 210 ∣ b ∧
    B = X ∪ (X.image (fun x => x+210)) ∪ (X.image (fun x => x+420+b*m)) ∧
    C = X ∪ (X.image (fun x => x+210+b*m)) ∪ (X.image (fun x => x+420+b*m)) ∧
    (∀ x ∈ A, rough (n+x)) ∧
    (∀ x ∈ B ∪ C, rough (3*n-x)) ∧
    (∀ X ∈ ([A,B,C] : List (Finset ℕ)),
      X ⊆ Finset.range n ∧ (∀ x ∈ X, Odd x) ∧ inj m X ∧ n ≤ 2*k*X.card ∧ k*X.card ≤ 2*n) ∧
    (∀ r ∈ Finset.range (2*m),
     (B.filter fun x => x % (2*m) = r).card = (C.filter fun x => x % (2*m) = r).card) ∧
    (∀ z : ℤ, corr B B z = corr C C z) ∧
    (∀ z : ℤ, ∀ s : ℤ, s = 1 ∨ s = -1 →
      ¬ (∀ x : ℤ, (∃ b ∈ B, x = s*(b:ℤ) + z) ↔ ∃ c ∈ C, x = (c:ℤ))) ∧
    (∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 2*j.natAbs ≤ h) → hit m A B j = hit m A C j) ∧
    n ≤ k^2 * hit m A B 1 ∧ n ≤ k^2 * hit m A B (-1) ∧
    plus m A B = plus m A C ∧ minus m A B = minus m A C ∧
    m * H m A B ≤ A.card * B.card + 2*m ∧ A.card * B.card ≤ m * H m A B + 2*m ∧
    n ≤ k^2 * F m A B d ∧ F m A B e = 0 ∧
    hit m A B 0 = 0 ∧ n ≤ k^2 * hit m A C 0

theorem doneCase (β : ℝ) (k h n m d e b : ℕ) (w : Stage k h n m d e b) (l t : ℝ)
    (hl : (k:ℝ)^β ≤ l) (g : FieldG k h n l t) :
    Claim β k m h n d e := by
  obtain ⟨f,he⟩ := w.evenE
  obtain ⟨P,Q,Z,U,X,hx,ha,hp,hq,hz,hu,hc,hh,hf,hy⟩ := harvest k h n m d e b w l t g f he
  obtain ⟨h1,⟨h2,h3⟩,h4,h5,h6,h7⟩ :=
    side n m b l X w.mpos w.evenM w.hm w.hu w.evenB w.npos hx hh.1 hy
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ :=
    hits m h b d e P Q Z U X w.mp w.big w.evenB w.dp (w.dm.trans w.divides) w.divides hh hf
  obtain ⟨i1,i2,i3,i4⟩ := fit k h n m d e b w f he
  rw [hp,hq,hz] at a2
  have hA : (A m b P Q Z U).card = 8*f*h := by omega
  rw [hc] at h2 h3
  refine ⟨A m b P Q Z U,B m b X,C m b X,X,b,w.big,w.little,w.wheel,rfl,rfl,
    fun x hx => hl.trans_lt (ha x hx).2.2,fun x hx => hl.trans_lt (h1 x hx),?_,
    h5,h6,h7,a3,?_,?_,a6,a7,?_,?_,?_,a10,a11,?_⟩
  · intro V hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with hv|hv|hv <;> subst V
    · exact ⟨fun x hx => mem_range.mpr (ha x hx).1,fun x hx => (ha x hx).2.1,a1,by rwa [hA]⟩
    · obtain ⟨u,v,z⟩ := h4 (B m b X) (by simp)
      exact ⟨u,v,z,by rwa [h2]⟩
    · obtain ⟨u,v,z⟩ := h4 (C m b X) (by simp)
      exact ⟨u,v,z,by rwa [h3]⟩
  · rwa [a4,hp]
  · rwa [a5,hq]
  · rw [a8,hp,hq,hA,h2,i4]
    exact Nat.le_add_right _ _
  · rw [a8,hp,hq,hA,h2,i4]
    exact Nat.le_add_right _ _
  · rwa [a9,hp]
  · rw [a12,hz]
    exact w.nd.le

theorem construct (β : ℝ) (hb : 0 < β) (hu : β < 1/4) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ 16 ≤ k ∧ Claim β k (2^k) (Nat.sqrt k) (2^k*Nat.sqrt k)
      (dy k ((2^k*Nat.sqrt k)/(k*k))) (dy k (2^k/k)) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (fields β hb hu)
  obtain ⟨k,h,n,m,d,e,b,hk,w⟩ := stages (N+K+16)
  obtain ⟨l,t,hl,g⟩ := hK k (by omega) h n m d e b w
  have hroot : Nat.sqrt k = h := by rw [w.kH,sq,Nat.sqrt_eq]
  refine ⟨k,by omega,by omega,?_⟩
  rw [← w.mK,hroot,← w.nH,w.levels.1,w.levels.2]
  exact doneCase β k h n m d e b w l t hl g

theorem obstruct (β : ℝ) (hb : (1:ℝ)/4 < β) (hu : β < 1) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ d e : ℕ, ¬ Claim β k (2^k) (Nat.sqrt k) (2^k*Nat.sqrt k) d e := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (necessary β hb hu)
  refine ⟨K,?_⟩
  rintro k hk d e ⟨V,Y,W,X,b,h1,h2,_,rfl,rfl,_,h3,h4,_⟩
  obtain ⟨h5,_,_,h6,_⟩ := h4 (B (2^k) b X) (by simp [B])
  exact hK k hk b h1 h2 X h3 h5 h6
end ShiftR
