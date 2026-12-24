import Conjectures.Bsd.ClosureP03TowerExistence

/-!
Adapted from OpenAI math (Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2):
OAI/NumberTheory/BSD/RADCOM/EC/Width/{Shift,DeckDefs,DeckTheta}.lean.
Deck translation on lines and unary theta powers.
-/

noncomputable section

namespace Conjectures.Bsd.C05Coupling.Deck

open CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space

variable {A B : Type} [CommRing A] [CommRing B]
variable {X Y : Space A} [Space.Group (X := X)] [Space.Group (X := Y)]

variable (L M : Line X) (t : pt A ⟶ X)

/-- Deck factor for L by identification with M. -/
def shiftFactor : X.Fn :=
  (L - M).canon 0 * (Space.translate t).comap ((M - L).canon 0)

/-- Translation (evaluation at x + t) with correction by deck factor. -/
def shift : X.Fn →ₗ[A] X.Fn where
  toFun s := shiftFactor L M t * (Space.translate t).comap s
  map_add' _ _ := by rw [map_add, mul_add]
  map_smul' _ _ := by rw [map_smul, mul_smul_comm]; rfl

theorem shift_def (s : X.Fn) :
    shift L M t s = shiftFactor L M t * (Space.translate t).comap s := rfl

theorem shift_def' (s : X.Fn) :
    shift L M t s =
      (L - M).canon 0 * (Space.translate t).comap ((M - L).canon 0 * s) := by
  rw [shift_def, shiftFactor, map_mul, mul_assoc]

theorem shiftFactor_isUnit : IsUnit (shiftFactor L M t) :=
  (Line.canon_isUnit ..).mul ((Line.canon_isUnit ..).map _)

section
variable [X.ProperConnected]

theorem shift_canon_mul (s : X.Fn) :
    shift L M t ((L - M).canon 0 * s) =
      (L - M).canon 0 * (Space.translate t).comap s := by
  rw [shift_def', ← mul_assoc, Line.canon_mul_symm, one_mul]

theorem shift_zero (s : X.Fn) : shift L M 0 s = s := by
  rw [shift_def', Space.translate_zero, id_comap, ← mul_assoc, Line.canon_mul_symm, one_mul]

theorem shift_add (u : pt A ⟶ X) (s : X.Fn) :
    shift L M (t + u) s = shift L M t (shift L M u s) := by
  rw [shift_def', shift_def' L M u, shift_canon_mul, Space.translate_add, comp_comap]

theorem shift_injective : Function.Injective (shift L M t) :=
  Function.LeftInverse.injective (g := shift L M (-t))
    (fun _ => by rw [← shift_add, neg_add_cancel, shift_zero])

end

theorem shiftFactor_mem {L M : Line X} {t : pt A ⟶ X}
    (h : (L - M).Ready 0) (he : M.pull (Space.translate t) = M) :
    shiftFactor L M t ∈ (L - L.pull (Space.translate t)).sects := by
  have k := Line.mul_mem h.canon_mem ((M - L).comap_mem (Space.translate t) h.symm.canon_mem)
  rw [Line.pull_sub, he, sub_add_sub_cancel] at k
  exact k

theorem shift_mem {L M : Line X} {t : pt A ⟶ X}
    (h : (L - M).Ready 0) (he : M.pull (Space.translate t) = M)
    {s : X.Fn} (hs : s ∈ L.sects) :
    shift L M t s ∈ L.sects := by
  have hm := Line.mul_mem (shiftFactor_mem h he) (L.comap_mem (Space.translate t) hs)
  rwa [sub_add_cancel] at hm

section
variable [X.ProperConnected]

theorem shiftFactor_add {L M L' M' : Line X}
    (h : (L - M).Ready 0) (h' : (L' - M').Ready 0) (t : pt A ⟶ X) :
    shiftFactor (L + L') (M + M') t = shiftFactor L M t * shiftFactor L' M' t := by
  rw [shiftFactor, shiftFactor, shiftFactor, add_sub_add_comm, h.canon_add h', add_sub_add_comm, h.symm.canon_add h'.symm, map_mul, mul_mul_mul_comm]

theorem shift_mul {L M L' M' : Line X}
    (h : (L - M).Ready 0) (h' : (L' - M').Ready 0) (t : pt A ⟶ X)
    (s s' : X.Fn) :
    shift (L + L') (M + M') t (s * s') = shift L M t s * shift L' M' t s' := by
  rw [shift_def, shift_def, shift_def, shiftFactor_add h h', map_mul, mul_mul_mul_comm]

theorem shiftFactor_trans {L M N : Line X}
    (h : (L - M).Ready 0) (k : (M - N).Ready 0) (t : pt A ⟶ X) :
    shiftFactor L N t = shiftFactor L M t * shiftFactor M N t := by
  rw [shiftFactor, shiftFactor, shiftFactor, k.canon_trans h, h.symm.canon_trans k.symm,
      mul_comm ((N - M).canon 0), map_mul, mul_mul_mul_comm]

theorem shift_eq_lower {L M N : Line X} {t : pt A ⟶ X}
    (h : (L - M).Ready 0) (k : (N - M).Ready 0)
    (hi : (Space.translate t).comap ((N - M).canon 0) = (N - M).canon 0) :
    shift L M t = shift L N t := by
  apply LinearMap.ext
  intro s
  have hm : shiftFactor M N t = 1 := by rw [shiftFactor, hi, Line.canon_mul_symm]
  rw [shift_def, shift_def, shiftFactor_trans h k.symm, hm, mul_one]

theorem translate_nsmul {n : ℕ} {t : pt A ⟶ X} (ht : n • t = 0) :
    Space.translate t ≫ (n • 𝟙 X) = n • 𝟙 X := by
  rw [(Hom.Additive.id.nsmul n).translate_comp, Hom.comp_nsmul,
      Category.comp_id, ht, Space.translate_zero, Category.comp_id]

theorem pull_nsmul_translate {L : Line X} {n : ℕ} {t : pt A ⟶ X} (ht : n • t = 0) :
    (L.pull (n • 𝟙 X)).pull (Space.translate t) = L.pull (n • 𝟙 X) := by
  rw [← Line.pull_comp, translate_nsmul ht]

theorem canon_invariant_nsmul {L : Line X} {n : ℕ} {t : pt A ⟶ X}
    (h : L.Ready 0) (ht : n • t = 0) :
    (Space.translate t).comap ((L.pull (n • 𝟙 X)).canon 0) = (L.pull (n • 𝟙 X)).canon 0 := by
  rw [← h.comap_canon (n • 𝟙 X) (by simp), ← comp_comap, translate_nsmul ht]

theorem shift_levels {L M N : Line X} {t : pt A ⟶ X} {n m : ℕ}
    (h : (L - M.pull (n • 𝟙 _)).Ready 0)
    (k : (M - N.pull (m • 𝟙 _)).Ready 0) (ht : n • t = 0) :
    shift L (M.pull (n • 𝟙 _)) t =
      shift L (N.pull ((n * m) • 𝟙 _)) t := by
  have e : N.pull ((n * m) • 𝟙 _) - M.pull (n • 𝟙 _) =
      (N.pull (m • 𝟙 _) - M).pull (n • 𝟙 _) := by
    rw [Line.pull_sub, ← Line.pull_comp, Hom.comp_nsmul, Category.comp_id, ← mul_smul, mul_comm]
  apply shift_eq_lower h
  · rw [e]
    exact k.symm.pull _ (by simp)
  · rw [e]
    exact canon_invariant_nsmul k.symm ht

end

/-- Deck translation on the unary theta power of degree d. -/
def thetaDeck (E : Curve) [E.Smooth A] (d : ℕ) (t : pt A ⟶ E.X A) :
    (E.X A).Fn →ₗ[A] (E.X A).Fn :=
  let n := addOrderOf t
  shift (d • E.theta A) (((d / n ^ 2) • E.theta A).pull (n • 𝟙 _)) t

theorem thetaDeck_def (E : Curve) [E.Smooth A] (d : ℕ) (t : pt A ⟶ E.X A) (s : (E.X A).Fn) :
    thetaDeck E d t s =
      shiftFactor (d • E.theta A)
        (((d / addOrderOf t ^ 2) • E.theta A).pull (addOrderOf t • 𝟙 _)) t *
      (Space.translate t).comap s := rfl

section Theta
variable [CubeLaw] (E : Curve) [E.Smooth A] {n d d' : ℕ} {t : pt A ⟶ E.X A}

theorem ready_theta_deg (n m : ℕ) :
    ((n ^ 2 * m) • E.theta A - (m • E.theta A).pull (n • 𝟙 _)).Ready 0 := by
  have h := (E.ready_theta_nsmul A n).nsmul m
  rw [smul_sub, ← mul_smul, mul_comm, ← Line.pull_nsmul] at h
  exact h

theorem thetaDeck_eq (hn : 0 < n) (ht : n • t = 0) (m : ℕ) :
    thetaDeck E (n ^ 2 * m) t =
      shift ((n ^ 2 * m) • E.theta A) ((m • E.theta A).pull (n • 𝟙 _)) t := by
  obtain ⟨k, rfl⟩ := addOrderOf_dvd_of_nsmul_eq_zero ht
  have hpos : 0 < addOrderOf t := Nat.pos_of_mul_pos_right hn
  dsimp only [thetaDeck]
  rw [mul_pow, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hpos _)]
  exact shift_levels (ready_theta_deg E _ _) (ready_theta_deg E _ _) (addOrderOf_nsmul_eq_zero _)

theorem thetaDeck_mem (hn : 0 < n) (ht : n • t = 0) (hd : n ^ 2 ∣ d)
    {s : (E.X A).Fn} (hs : s ∈ (d • E.theta A).sects) :
    thetaDeck E d t s ∈ (d • E.theta A).sects := by
  obtain ⟨m, rfl⟩ := hd
  rw [thetaDeck_eq E hn ht]
  exact shift_mem (ready_theta_deg E ..) (pull_nsmul_translate ht) hs

theorem thetaDeck_mul (hn : 0 < n) (ht : n • t = 0) (hd : n ^ 2 ∣ d) (hd' : n ^ 2 ∣ d')
    (s s' : (E.X A).Fn) :
    thetaDeck E (d + d') t (s * s') = thetaDeck E d t s * thetaDeck E d' t s' := by
  obtain ⟨m, rfl⟩ := hd
  obtain ⟨m', rfl⟩ := hd'
  rw [← mul_add, thetaDeck_eq E hn ht, thetaDeck_eq E hn ht, thetaDeck_eq E hn ht,
      mul_add, add_smul, add_smul, Line.pull_add]
  exact shift_mul (ready_theta_deg E ..) (ready_theta_deg E ..) ..

end Theta

end Conjectures.Bsd.C05Coupling.Deck
