import Conjectures.TriangleLogSaving.Gc06.Local

open Finset
open scoped BigOperators Classical
noncomputable section
namespace TileC

variable {k : ℕ} {s : Ix k → ℤ}

private def capFace (b : Bool) (η : Fin k → Bool) : Face k
  | none => b
  | some j => η j

private lemma tipCap (s : Ix k → ℤ) (b : Bool) (η : Fin k → Bool) :
    tip s 3 (capFace b η) = bit b * swing s + slab s η := by
  rw [tip, Fintype.sum_option]
  rfl

private lemma encDigitS (s : Ix k → ℤ) (ε : Face k) :
    enc s (digit 3 ε) = slab s (fun j => ε (some j)) := by
  unfold enc
  rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_option]
  simp [digit, axes, ite_mul, slab, bit]

private lemma memSeedD {x : ℤ} :
    x ∈ seed s ↔ ∃ ε, x = enc s (digit 3 ε) := by
  simp [seed, shape, eq_comm]

theorem basisOK {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) : BasisOK s := by
  refine ⟨fun _ _ _ h => (tip_eq hs h).2, ?_, ?_⟩
  · intro η ξ h
    have he : tip s 3 (capFace true η) = tip s 3 (capFace true ξ) := by
      rw [tipCap, tipCap, h]
    exact funext fun j => congrFun (tip_eq hs he).2 (some j)
  · ext x
    rw [memSeedD]
    constructor
    · rintro ⟨ε,rfl⟩
      exact mem_image.mpr ⟨_, mem_univ _, (encDigitS s ε).symm⟩
    · intro hx
      obtain ⟨η,_,rfl⟩ := mem_image.mp hx
      exact ⟨capFace true η, (encDigitS s (capFace true η)).symm⟩

theorem seedCard {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) : (seed s).card = 2^k := by
  rw [(basisOK hs).2.2, card_image_of_injective _ (basisOK hs).2.1]
  simp

private lemma seedCap (hs : UnitS s) (z : ℤ) (b : Bool) :
    z - bit b * swing s ∈ seed s ↔ ∃ η, z = tip s 3 (capFace b η) := by
  rw [(basisOK hs).2.2]
  simp only [mem_image, mem_univ, true_and, tipCap]
  exact exists_congr fun _ => by omega

theorem pairSeed {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) (z : ℤ) :
  ii (full s 3) z = ii (seed s) (z-swing s) + ii (seed s) (z+swing s) := by
  have h₁ := seedCap hs z true
  have h₂ := seedCap hs z false
  simp [bit] at h₁ h₂
  have hu : z ∈ full s 3 ↔ z-swing s ∈ seed s ∨ z+swing s ∈ seed s := by
    rw [full_iff, h₁, h₂]
    constructor
    · rintro ⟨ε,rfl⟩
      have he : ε = capFace (ε none) (fun j => ε (some j)) :=
        funext fun j => by cases j <;> rfl
      cases hb : ε none
      · right
        exact ⟨_, congrArg (tip s 3) (hb ▸ he : ε = capFace false (fun j => ε (some j)))⟩
      · left
        exact ⟨_, congrArg (tip s 3) (hb ▸ he : ε = capFace true (fun j => ε (some j)))⟩
    · rintro (⟨η,e⟩ | ⟨η,e⟩) <;> exact ⟨_,e⟩
  have hd : z-swing s ∈ seed s → z+swing s ∉ seed s := by
    rw [h₁, h₂]
    rintro ⟨η,hη⟩ ⟨ξ,hξ⟩
    have h : true = false := congrFun (tip_eq hs (hη.symm.trans hξ)).2 none
    contradiction
  by_cases hp : z-swing s ∈ seed s
  · simp [ii, hu, hp, hd hp]
  · simp [ii, hu, hp]


private lemma digitSmall (ε : Face k) (j : Ix k) : |digit 3 ε j| ≤ 1 := by
  change |if j ∈ axes k 3 then bit (ε j.2) else 0| ≤ 1
  split <;> simp [bit_abs]

private lemma overlapS (hs : UnitS s) {z : ℤ} {a b : Ix k → ℤ}
    (ha : ∀ l, |a l| ≤ 2) (hb : ∀ l, |b l| ≤ 2)
    (h : z - enc s a ∈ seed s) (h' : z - enc s b ∈ seed s) :
    ∃ ε η : Face k, digit 3 ε + a = digit 3 η + b := by
  obtain ⟨ε,he⟩ := memSeedD.mp h
  obtain ⟨η,hf⟩ := memSeedD.mp h'
  refine ⟨ε,η,coords hs ?_ ?_ ?_⟩
  · intro l
    simp only [Pi.add_apply]
    have := abs_le.mp (digitSmall ε l)
    have := abs_le.mp (ha l)
    rw [abs_le]
    omega
  · intro l
    simp only [Pi.add_apply]
    have := abs_le.mp (digitSmall η l)
    have := abs_le.mp (hb l)
    rw [abs_le]
    omega
  · rw [enc_add,enc_add]
    omega

private def spikeD (i : Fin 4) (j : Fin k) (b : Bool) (l : Ix k) : ℤ :=
  if l = (i,some j) then 2 * bit b else 0

private lemma spikeSmall (i : Fin 4) (j : Fin k) (b : Bool) (l : Ix k) :
    |spikeD i j b l| ≤ 2 := by
  unfold spikeD
  split <;> simp [abs_mul, bit_abs]

private lemma encSpike (s : Ix k → ℤ) (i : Fin 4) (j : Fin k) (b : Bool) :
    enc s (spikeD i j b) = 2 * bit b * s (i,some j) := by
  simp [spikeD, enc, ite_mul]

private lemma spikeMem (s : Ix k → ℤ) (j : Fin k) {x : ℤ} :
    x ∈ nbs s j ↔ ∃ i b, x = enc s (spikeD i j b) := by
  simp only [nbs, mem_union, mem_image, mem_univ, true_and, encSpike]
  constructor
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨i,true,by simp [bit]⟩
    · exact ⟨i,false,by simp [bit]⟩
  · rintro ⟨i,b,rfl⟩
    cases b
    · exact Or.inr ⟨i, by simp [bit]⟩
    · exact Or.inl ⟨i, by simp [bit]⟩

private lemma oneSpike (hs : UnitS s) (j : Fin k) (z : ℤ)
    (x : ℤ) (hx : x ∈ nbs s j) (y : ℤ) (hy : y ∈ nbs s j)
    (ex : z-x ∈ seed s) (ey : z-y ∈ seed s) : x = y := by
  obtain ⟨i,b,rfl⟩ := (spikeMem s j).mp hx
  obtain ⟨l,c,rfl⟩ := (spikeMem s j).mp hy
  obtain ⟨ε,η,he⟩ := overlapS hs (spikeSmall i j b) (spikeSmall l j c) ex ey
  have hi := congrFun he (i,some j)
  have hl := congrFun he (l,some j)
  have hil : i = l := by
    by_contra hn
    by_cases hi3 : i = 3
    · have hl3 : l ≠ 3 := fun h => hn (hi3.trans h.symm)
      simp [spikeD, digit, axes, Ne.symm hn, hl3] at hl
      cases c <;> norm_num [bit] at hl
    · simp [spikeD, digit, axes, hn, hi3] at hi
      cases b <;> norm_num [bit] at hi
  subst l
  have hb : b = c := by
    have hd := abs_le.mp (digitSmall ε (i,some j))
    have hd' := abs_le.mp (digitSmall η (i,some j))
    simp only [Pi.add_apply,spikeD,ite_true] at hi
    cases b <;> cases c <;> simp [bit] at hi ⊢ <;> omega
  rw [hb]

private lemma hasSpike (j : Fin k) (z : ℤ) (hz : z ∈ seed s) :
    ∃ x ∈ nbs s j, z-x ∈ seed s := by
  obtain ⟨ε,rfl⟩ := memSeedD.mp hz
  refine ⟨enc s (spikeD 3 j (ε (some j))), (spikeMem s j).mpr ⟨3,_,rfl⟩,
    memSeedD.mpr ⟨flip ε j, ?_⟩⟩
  rw [← enc_sub]
  apply congrArg (enc s)
  funext l
  obtain ⟨i,u⟩ := l
  by_cases hu : u = some j
  · subst u
    by_cases hi : i = 3
    · subst i
      cases h : ε (some j) <;> norm_num [digit,axes,flip,spikeD,bit,h]
    · simp [digit,axes,spikeD,hi]
  · simp [digit,spikeD,flip,hu]

private lemma sumLampD {A C : Finset ℤ} {z : ℤ}
    (h : ∀ x ∈ C, ∀ y ∈ C, z-x ∈ A → z-y ∈ A → x = y) :
    (∑ x ∈ C, ii A (z-x)) = if ∃ x ∈ C, z-x ∈ A then 1 else 0 := by
  split
  · rename_i he
    obtain ⟨x,hx,hz⟩ := he
    rw [sum_eq_single_of_mem x hx]
    · simp [ii,hz]
    intro y hy hne
    exact ite_eq_right fun e => hne (h y hy x hx e hz)
  · rename_i he
    exact sum_eq_zero fun x hx => ite_eq_right fun e => he ⟨x,hx,e⟩

theorem seedMask {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) (j : Fin k) (z : ℤ) :
  lamp (mark (seed s) (nbs s j) {0} z) := by
  rw [mark,sig,sum_singleton,sub_zero,sumLampD (oneSpike hs j z)]
  by_cases hz : z ∈ seed s
  · simp [lamp,ii,hz,hasSpike j z hz]
  · rw [ii, ite_eq_right hz, sub_zero]
    split <;> simp [lamp]

private lemma claspWave (s : Ix k → ℤ) (t : Fin 3) {x : ℤ} (hx : x ∈ clasp s t) :
    ∃ (i : Fin 4) (b : Bool), x = enc s (wave i (fun _ => b)) := by
  have hp (i : Fin 4) : ∃ (l : Fin 4) (b : Bool), -peak s i = enc s (wave l (fun _ => b)) :=
    ⟨i,false,by rw [enc_wave,peak,← tip_neg]; rfl⟩
  have hq : ∃ (l : Fin 4) (b : Bool), peak s 3 = enc s (wave l (fun _ => b)) :=
    ⟨3,true,(enc_wave _ _ _).symm⟩
  fin_cases t <;> simp [clasp] at hx
  · rcases hx with rfl|rfl|rfl|rfl <;> first | exact hp _ | exact hq
  · rcases hx with rfl|rfl|rfl|rfl <;> first | exact hp _ | exact hq
  · rcases hx with rfl|rfl <;> exact hp _

private lemma oneClasp (hs : UnitS s) (t : Fin 3) (z : ℤ)
    (x : ℤ) (hx : x ∈ clasp s t) (y : ℤ) (hy : y ∈ clasp s t)
    (ex : z-x ∈ seed s) (ey : z-y ∈ seed s) : x = y := by
  obtain ⟨i,b,rfl⟩ := claspWave s t hx
  obtain ⟨l,c,rfl⟩ := claspWave s t hy
  obtain ⟨ε,η,he⟩ := overlapS hs (fun r => (wave_abs _ _ r).trans (by decide))
    (fun r => (wave_abs _ _ r).trans (by decide)) ex ey
  have hi := congrFun he (i,none)
  simp [digit,axes,wave] at hi
  by_cases hil : i = l
  · subst l
    simp at hi
    rw [bit_inj hi]
  · simp [hil] at hi
    have := bit_abs b
    simp [hi] at this

theorem seedClasp {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) (t : Fin 3) (z : ℤ) :
  lamp (mark (seed s) (clasp s t) ∅ z) := by
  rw [mark,sig,sum_empty,sub_zero,sumLampD (oneClasp hs t z)]
  split <;> simp [lamp]

end TileC
