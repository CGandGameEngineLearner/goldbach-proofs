import Conjectures.TriangleLogSaving.Eg05.Level

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Local

def all8 {R : Type} (P : R → Prop) (x : Oct R) :=
  P x.a ∧ P x.b ∧ P x.c ∧ P x.d ∧ P x.e ∧ P x.f ∧ P x.g ∧ P x.h

def reduced (q : ℕ) (x : Seed) := all8 (fun i => Nat.Coprime i q) x

def Plan (q : ℕ) (B : ℝ) (G : Seed → Prop) :=
  ∃ S : Finset Seed, B ≤ S.card ∧ (∀ r ∈ S, reduced q r) ∧
    Set.InjOn (residue q) ↑S ∧ ∀ r ∈ S, ∀ x, residue q x = residue q r → G x

variable {q r : ℕ} {B C : ℝ} {G H : Seed → Prop} {x y : Seed}

lemma same_iff : residue q x = residue q y ↔
    x.a ≡ y.a [MOD q] ∧ x.b ≡ y.b [MOD q] ∧ x.c ≡ y.c [MOD q] ∧ x.d ≡ y.d [MOD q] ∧
    x.e ≡ y.e [MOD q] ∧ x.f ≡ y.f [MOD q] ∧ x.g ≡ y.g [MOD q] ∧ x.h ≡ y.h [MOD q] := by
  rw [Oct.ext_eq]
  simp only [residue,Oct.map,ZMod.natCast_eq_natCast_iff]

lemma same_of_dvd (h : q ∣ r) (he : residue r x = residue r y) :
    residue q x = residue q y := by
  rw [same_iff] at he ⊢
  obtain ⟨a,b,c,d,e,f,g,i⟩ := he
  exact ⟨a.of_dvd h,b.of_dvd h,c.of_dvd h,d.of_dvd h,e.of_dvd h,f.of_dvd h,g.of_dvd h,i.of_dvd h⟩

lemma reduced_iff : reduced q x ↔ all8 IsUnit (residue q x) := by
  simp only [reduced,all8,residue,Oct.map,ZMod.isUnit_iff_coprime]

lemma reduced_of_same (h : reduced q y) (he : residue q x = residue q y) :
    reduced q x := reduced_iff.mpr (he.symm ▸ (reduced_iff.mp h))

lemma reduced_mul (h : reduced q x) (g : reduced r x) : reduced (q*r) x := by
  simp only [reduced,all8,Nat.coprime_mul_iff_right] at h g ⊢
  tauto

def merge (h : q.Coprime r) (p : Seed × Seed) : Seed :=
  let f := fun a b => (Nat.chineseRemainder h a b).val
  ⟨f p.1.a p.2.a,f p.1.b p.2.b,f p.1.c p.2.c,f p.1.d p.2.d,
    f p.1.e p.2.e,f p.1.f p.2.f,f p.1.g p.2.g,f p.1.h p.2.h⟩

lemma merge_left (h : q.Coprime r) (p : Seed × Seed) : residue q (merge h p) = residue q p.1 := by
  rw [same_iff]
  dsimp only [merge]
  repeat' first | constructor | exact (Nat.chineseRemainder h _ _).property.1

lemma merge_right (h : q.Coprime r) (p : Seed × Seed) : residue r (merge h p) = residue r p.2 := by
  rw [same_iff]
  dsimp only [merge]
  repeat' first | constructor | exact (Nat.chineseRemainder h _ _).property.2

lemma Plan.combine (a : Plan q B G) (b : Plan r C H) (h : q.Coprime r) (hc : 0 ≤ C) :
    Plan (q*r) (B*C) (fun x => G x ∧ H x) := by
  obtain ⟨S,hs,rs,es,gs⟩ := a
  obtain ⟨T,ht,rt,et,gt⟩ := b
  have hi : Set.InjOn (fun p => residue (q*r) (merge h p)) ↑(S ×ˢ T) := by
    intro x hx y hy he
    have h₁ := same_of_dvd (dvd_mul_right q r) he
    have h₂ := same_of_dvd (dvd_mul_left r q) he
    rw [merge_left,merge_left] at h₁
    rw [merge_right,merge_right] at h₂
    obtain ⟨x₁,x₂⟩ := mem_product.mp hx
    obtain ⟨y₁,y₂⟩ := mem_product.mp hy
    exact Prod.ext (es x₁ y₁ h₁) (et x₂ y₂ h₂)
  refine ⟨(S ×ˢ T).image (merge h),?_,?_,?_,?_⟩
  · rw [card_image_iff.mpr (show Set.InjOn (merge h) ↑(S ×ˢ T)
      from fun _ hx _ hy he => hi hx hy (congrArg (residue _) he)),card_product,Nat.cast_mul]
    exact mul_le_mul hs ht hc (by positivity)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    exact reduced_mul (reduced_of_same (rs _ h₁) (merge_left h x))
      (reduced_of_same (rt _ h₂) (merge_right h x))
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact congrArg (merge h) (hi hu hv he)
  · intro z hz x he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hy
    exact ⟨gs _ h₁ x ((same_of_dvd (dvd_mul_right q r) he).trans (merge_left h y)),
      gt _ h₂ x ((same_of_dvd (dvd_mul_left r q) he).trans (merge_right h y))⟩

lemma Plan.change (h : Plan q B G) (g : ∀ x, G x → H x) : Plan q B H := by
  obtain ⟨S,hs,rs,es,gs⟩ := h
  exact ⟨S,hs,rs,es,fun r hr x he => g x (gs r hr x he)⟩

lemma Plan.residues [NeZero q] (F : Oct (ZMod q) → Prop) (S : Finset (Oct (ZMod q)))
    (hs : B ≤ S.card) (h : ∀ z ∈ S, all8 IsUnit z ∧ F z) :
    Plan q B (fun x => F (residue q x)) := by
  let f := fun z : Oct (ZMod q) => z.map ZMod.val
  have he (z : Oct (ZMod q)) : residue q (f z) = z := by
    simp only [f,residue,Oct.map,ZMod.natCast_zmod_val]
  have hi := Function.LeftInverse.injective (f:=f) (g:=residue q) he
  refine ⟨S.image f,by rwa [card_image_of_injective _ hi],?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    erw [reduced_iff,he]; exact (h _ hz).1
  · intro x hx y hy e
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    rw [he,he] at e
    rw [e]
  · intro y hy x e
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [e,he]; exact (h _ hz).2

def pattern : Seed := ⟨1,1,3,1,1,3,1,1⟩
def Pattern (x : Seed) := residue 8 x = residue 8 pattern
theorem pattern_plan : Plan 8 1 Pattern := by
  refine ⟨{pattern},by simp,?_,by rw [coe_singleton]; exact Set.injOn_singleton _ _,?_⟩
  · simp only [mem_singleton,forall_eq]
    simp only [reduced,all8,pattern] <;> decide
  · intro r hr x h
    exact h.trans (congrArg _ (mem_singleton.mp hr))

end EG05.Local
end
