import Conjectures.TriangleLogSaving.Gc06.Street

-- The integer images and translation argument adapt our GB04 Pair, based on our GB03.
open Finset
open scoped Classical
noncomputable section
namespace TileC

variable {k : ℕ} {s : Ix k → ℤ} {v : V k}

private theorem tipSeed (s : Ix k → ℤ) (u : Face k) :
    tip s 3 u = bit (u none) * swing s + slab s (fun j => u (some j)) := by
  rw [tip, Fintype.sum_option]
  rfl

private theorem digitSlab (s : Ix k → ℤ) (b : Bool) :
    enc s (digit 3 (fun _ => b)) = slab s (fun _ => b) := by
  unfold enc
  rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_option]
  simp [digit, axes, ite_mul, slab, bit]

private theorem readTranslation (hk : 0 < k) (hs : UnitS s) (r : ℤ) :
    (∀ b ∈ seed s, b+r ∈ allF s) ↔ r = swing s ∨ r = -swing s := by
  constructor
  · intro h
    have frontHit (b : Bool) : ∃ i : Fin 4, ∃ u : Face k,
        enc s (digit 3 (fun _ => b)) + r = tip s i u := by
      have hmem : enc s (digit 3 (fun _ => b)) ∈ seed s :=
        mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp (h _ hmem)
      exact ⟨i, full_iff.mp hi⟩
    obtain ⟨i,u,hu⟩ := frontHit true
    obtain ⟨j,w,hw⟩ := frontHit false
    have eq : wave i u - wave j w = digit 3 (fun _ => true) - digit 3 (fun _ => false) := by
      apply coords hs
      · intro l
        simp only [Pi.sub_apply, abs_le]
        have := abs_le.mp (wave_abs i u l)
        have := abs_le.mp (wave_abs j w l)
        omega
      · intro l
        simp only [Pi.sub_apply, digit]
        split <;> norm_num
      · rw [enc_sub, enc_sub, enc_wave, enc_wave, ← hu, ← hw]
        ring
    have high (a : Fin k) : wave i u (3,some a) = 1 := by
      have hv := congrFun eq (3, some a)
      have := abs_le.mp (wave_abs i u (3,some a))
      have := abs_le.mp (wave_abs j w (3,some a))
      simp [digit,axes] at hv
      omega
    have hi : i = 3 := by
      by_contra hn
      have := high ⟨0,hk⟩
      simp [wave, Ne.symm hn] at this
    subst i
    have all : (fun a => u (some a)) = (fun _ => true) := by
      funext a
      apply bit_inj
      simpa [wave, bit] using high a
    rw [tipSeed, all, digitSlab] at hu
    cases e : u none <;> simp [bit,e] at hu <;> omega
  · intro hr b hb
    rw [(basisOK hs).2.2] at hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    refine mem_biUnion.mpr ⟨3, mem_univ _, full_iff.mpr ?_⟩
    obtain ⟨c, hc⟩ : ∃ c : Bool, r = bit c * swing s := by
      rcases hr with h | h
      · exact ⟨true, by simp [bit,h]⟩
      · exact ⟨false, by simp [bit,h]⟩
    refine ⟨fun p => p.elim c a, ?_⟩
    rw [tipSeed, add_comm, hc]
    rfl

private theorem readPanel (h : Dry v) (x : ℤ) :
    v.col 3 x = ii v.X (x-swing v.s) + ii v.X (x+swing v.s) := by
  have hx := (products h).1
  rw [hx, hx, V.col, hot, mark, mark, mark, sig, sig, sig]
  simp_rw [pairSeed h.hs, show ∀ y : ℤ, x-y-swing v.s = x-swing v.s-y from
    fun y => by omega, show ∀ y : ℤ, x-y+swing v.s = x+swing v.s-y from fun y => by omega]
  rw [sum_add_distrib, sum_add_distrib]
  ring

private theorem twoPoints (h : Dry v) (n : ℤ) (F : Finset ℤ)
    (hf : ∀ z : ℤ, z ∈ F ↔ n-z-swing v.s ∈ v.X ∧ n-z+swing v.s ∈ v.X) :
    F.card = 2 := by
  have eq : F = {n-v.t (.inr 0), n-v.t (.inr 1)} := by
    ext z
    have hit : v.col 3 (n-z) = 2 ↔
        n-z-swing v.s ∈ v.X ∧ n-z+swing v.s ∈ v.X := by
      rw [readPanel h]
      by_cases hm : n-z-swing v.s ∈ v.X <;> by_cases hp : n-z+swing v.s ∈ v.X <;>
        norm_num [ii, hm, hp]
    rw [hf, ← hit, (products h).2.2.2.1, mem_insert, mem_singleton]
    omega
  have hn : v.t (.inr 0) ≠ v.t (.inr 1) := h.inj.ne (by simp)
  rw [eq]
  simp [hn]

theorem pairOK {k N m : ℕ} {v : V k} (hk : 0 < k) (h : Ready N m v) :
let P := v.P
let E := v.E
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
let pair := fun w : ℕ → ℝ =>
 ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
   ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
   ∀ z : ℤ, 2 * ext w z = ind Pz (z-j) + ind Pz (z-k)
pair (fun x => v.panel 3 x / 2) := by
  intro P E ind Pz Ez ext tr pair
  obtain ⟨_,_,_,_,hz,_,_,_,_,_,hl,_,_,cov⟩ := street h
  let n : ℤ := v.n
  let X := v.X
  have ep (z : ℤ) : z ∈ Pz ↔ ∃ x ∈ P, z = (x:ℤ) := by
    simp [Pz,Finset.bind_def,eq_comm]
  have ee (z : ℤ) : z ∈ Ez ↔ ∃ x ∈ E, z = (x:ℤ) := by
    simp [Ez,Finset.bind_def,eq_comm]
  have mir (z : ℤ) : z ∈ Ez ↔ n-z ∈ mirror v.n E := by
    rw [ee]
    unfold mirror
    simp only [Set.mem_ofPred_eq,n,sub_right_inj]
  have frontZ (z : ℤ) : z ∈ Pz ↔ n-z-v.S ∈ X := by
    rw [ep]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have hy' := hz y hy
      rw [show n-(face v.n (y+v.S):ℤ)-v.S = y by unfold n face; omega]
      exact hy
    · intro hy
      have hy' := hz _ hy
      refine ⟨_,mem_image_of_mem (fun y => face v.n (y+v.S)) hy,?_⟩
      unfold face
      unfold n at *
      omega
  have moves (l : ℤ) : tr l ↔ v.S-l = swing v.s ∨ v.S-l = -swing v.s := by
    rw [← readTranslation hk h.hs]
    constructor
    · intro ht b hb
      by_contra hn
      obtain ⟨x,hx,hex,_⟩ := cov _ hn
      have hy : x+b ∈ X := (products h.toDry).2.1 _
        (mem_insert_of_mem (mem_union_right _ hx)) b hb
      have hp : n-(x+b)-v.S ∈ Pz := (frontZ _).mpr (by
        rw [show n-(n-(x+b)-v.S)-v.S = x+b by omega]; exact hy)
      have he := (mir _).mp (ht _ hp)
      exact hex (by rwa [show x+(b+(v.S-l)) = n-(n-(x+b)-v.S+l) by omega])
    · intro ht p hp
      apply (mir _).mpr
      have hx : n-p-v.S ∈ v.X := (frontZ _).mp hp
      obtain ⟨x, hx, hy⟩ := mem_biUnion.mp (mem_filter.mp hx).1
      obtain ⟨b, hb, he⟩ := mem_image.mp hy
      rw [show n-(p+l) = x+(b+(v.S-l)) by omega]
      exact hl _ hx _ (ht _ hb)
  let j := v.S - swing v.s
  let k := v.S + swing v.s
  have hp := show 0 < swing v.s from h.hs.2.1 (3,none)
  have hj : tr j := (moves j).mpr (by unfold j; omega)
  have hk : tr k := (moves k).mpr (by unfold k; omega)
  have mj (z : ℤ) : z-j ∈ Pz ↔ n-z-swing v.s ∈ X := by
    rw [frontZ, show n-(z-j)-v.S = n-z-swing v.s by unfold j; omega]
  have mk (z : ℤ) : z-k ∈ Pz ↔ n-z+swing v.s ∈ X := by
    rw [frontZ, show n-(z-k)-v.S = n-z+swing v.s by unfold k; omega]
  refine ⟨j,k,by unfold j k; omega,hj,hk,?_,?_,?_⟩
  · intro l htr
    have := (moves l).mp htr
    unfold j k
    omega
  · apply twoPoints h.toDry n
    intro z
    have im (a : ℤ) : z ∈ Pz.image (fun x => x+a) ↔ z-a ∈ Pz := by
      simp [sub_eq_add_neg]
    rw [mem_inter,im,im,mj,mk]
  · intro z
    by_cases he : z ∈ Ez
    · obtain ⟨x,hx,rfl⟩ := (ee _).mp he
      rw [show ext (fun x => v.panel 3 x / 2) (x:ℤ) = v.panel 3 x / 2 by simp [ext,he]]
      rw [V.panel, readPanel h.toDry]
      simp only [ii,ind,mj,mk,n,X]
      ring
    · have hno (l : ℤ) (ht : tr l) : z-l ∉ Pz := by
        intro hm
        exact he (by simpa using ht _ hm)
      simp [ext,he,ind,hno j hj,hno k hk]

end TileC
