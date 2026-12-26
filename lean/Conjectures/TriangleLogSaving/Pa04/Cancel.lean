import Conjectures.TriangleLogSaving.Pa04.Defs

namespace PA4
open PairErasure Finset OV03

-- One surviving reading cannot carry a nonzero direction.
lemma alone {i : ℕ} (hi : i ∈ I) {w : W}
    (h : ∀ u ∈ I, u ≠ i → ev u w = 0) : w = 0 := by
  have hh := PairErasure.single (row i) (mem_image_of_mem row hi) (extD w) (by
    intro U hu
    obtain ⟨hne,hm⟩ := mem_erase.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact h j hj (fun e => hne (congrArg row e)))
  funext u
  simpa only [extD,dite_eq_left u.isLt, Pi.zero_apply, Fin.eta] using
    hh u.val (mem_range.mpr u.isLt)

lemma forced_pair {a c : ℕ} {w : W} (ha : a ∈ I) (hc : c ∈ I) (ne : w ≠ 0)
    (h : ∀ u ∈ I, ev u w ≠ 0 → u = a ∨ u = c) : exactOn {a,c} w := by
  intro u hu
  rw [mem_insert,mem_singleton]
  refine ⟨h u hu,?_⟩
  rintro (rfl | rfl) hz
  · apply ne
    apply alone hc
    intro j hj hjc
    by_contra hn
    exact hn ((Or.resolve_right (h j hj hn) hjc).symm ▸ hz)
  · apply ne
    apply alone ha
    intro j hj hja
    by_contra hn
    exact hn ((Or.resolve_left (h j hj hn) hja).symm ▸ hz)

-- Kill the b reading, retaining a nonzero vector by the value of f.
lemma cancel_at {S : Submodule ℝ W} {a b c : ℕ}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    {s : Finset ℕ} (sub : s ⊆ {a,b,c}) (bin : b ∈ s)
    {x y : W} (hx : x ∈ S) (hy : y ∈ S)
    (ex : exactOn {a,b,c} x) (ey : exactOn s y)
    {f : W →ₗ[ℝ] ℝ} (nx : f x ≠ 0) (zy : f y = 0) :
    has S {a,c} := by
  let w := ev b y • x - ev b x • y
  have ne : w ≠ 0 := by
    intro hz
    have h := congrArg f hz
    simp only [w,map_sub,map_smul,smul_eq_mul,zy,mul_zero,sub_zero,map_zero] at h
    exact mul_ne_zero ((ey b hb).mpr bin) nx h
  refine ⟨w,S.sub_mem (S.smul_mem _ hx) (S.smul_mem _ hy),forced_pair ha hc ne ?_⟩
  intro u hu hn
  by_contra hout
  by_cases e : u = b
  · subst u
    exact hn (by simp only [w,map_sub,map_smul,smul_eq_mul,mul_comm,sub_self])
  have o : u ∉ ({a,b,c} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    exact fun h => hout (h.imp_right (fun r => r.resolve_left e))
  have zx : ev u x = 0 := by
    by_contra h
    exact o ((ex u hu).mp h)
  have z : ev u y = 0 := by
    by_contra h
    exact o (sub ((ey u hu).mp h))
  exact hn (by simp [w,zx,z])

lemma use_pair {S : Submodule ℝ W} {a b c : ℕ}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (ca : c ≠ a) (cb : c ≠ b)
    (ht : has S {a,b,c}) (hp : has S {a,b}) : has S {a,c} := by
  obtain ⟨x,hx,ex⟩ := ht
  obtain ⟨y,hy,ey⟩ := hp
  apply cancel_at ha hb hc (s := {a,b}) (by simp) (by simp) hx hy ex ey
    (f := ev c) ((ex c hc).mpr (by simp))
  by_contra h
  exact (show c ∉ ({a,b} : Finset ℕ) by simp [ca,cb]) ((ey c hc).mp h)

end PA4
