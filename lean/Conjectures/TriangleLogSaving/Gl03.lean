import Mathlib

namespace GQ1
open scoped Classical

noncomputable def extW (E : Finset ℕ) (w : ℕ → ℝ) (z : ℤ) : ℝ :=
  if ∃ x ∈ E, z = (x:ℤ) then w z.toNat else 0

def Sym (P : Finset ℕ) (s : ℕ) (W : ℤ → ℝ) :=
  ∀ d : ℤ, (∑ p ∈ P, W ((p:ℤ)+d)) = ∑ p ∈ P, W ((p:ℤ)+((s:ℤ)-d))

end GQ1

namespace GL3
open scoped Classical
noncomputable section

def P (m : ℕ) := insert 0 ((Finset.range m).image fun i => 2*i+1)
def s (m : ℕ) := 60*m+1
def D (m : ℕ) : Finset ℕ := {30*m,30*m+1,10*m,10*m+1,10*m+2,50*m+1,50*m,50*m-1}
def E (m : ℕ) := (D m).biUnion fun d => (P m).image (fun x => x+d)
def dot (m j x : ℕ) : ℝ := if ∃ p ∈ P m, x = p+j then 1 else 0
def comb (m : ℕ) (a b c d : ℝ) (x : ℕ) : ℝ :=
  a * (dot m (30*m) x + dot m (30*m+1) x) +
  b * (dot m (10*m) x + dot m (50*m+1) x) +
  c * (dot m (10*m+1) x + dot m (50*m) x) +
  d * (dot m (10*m+2) x + dot m (50*m-1) x)

def property : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ w : ℕ → ℝ,
    GQ1.Sym (P m) (s m) (GQ1.extW (E m) w) ↔
    ∃ a b c d : ℝ, ∀ x ∈ E m, w x = comb m a b c d x

end
end GL3

namespace GL3
noncomputable section
open scoped Classical

def H (m : ℕ) : ℤ := 2*m
def T (m : ℕ) : ℤ := 60*m+1
def K (m : ℕ) (W : ℤ → ℝ) (t : ℤ) := W t - W (T m+H m-t)
def con (m : ℕ) (f : ℤ → ℝ) (t : ℤ) := ∑ p ∈ P m, f (t-p)

theorem pSum (m : ℕ) (f : ℤ → ℝ) :
    (∑ p ∈ P m, f p) = f 0 + ∑ i ∈ Finset.range m, f (2*i+1) := by
  unfold P
  rw [Finset.sum_insert (by simp), Finset.sum_image]
  · simp
  intro i _ j _ e
  change 2*i+1 = 2*j+1 at e
  omega

theorem conDef (m : ℕ) (f : ℤ → ℝ) (t : ℤ) :
    con m f t = f t + ∑ i ∈ Finset.range m, f (t-(2*i+1)) := by
  simpa only [con, sub_zero] using pSum m (fun z => f (t-z))

theorem core (m : ℕ) (W : ℤ → ℝ) (hw : GQ1.Sym (P m) (s m) W) (t : ℤ) :
    con m (K m W) t = W t - W (t-H m) := by
  have he : (∑ p ∈ P m, W (T m+H m-(t-p))) = ∑ p ∈ P m, W (p+(t-H m)) := by
    have e := hw (T m+H m-t)
    have hs : (s m : ℤ) = T m := by simp [s,T]
    rw [hs, show T m-(T m+H m-t)=t-H m by abel] at e
    rw [← e]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    abel
  have hr : (∑ i ∈ Finset.range m, W (2*(i:ℤ)+1+(t-H m))) =
      ∑ i ∈ Finset.range m, W (t-(2*i+1)) := by
    rw [← Finset.sum_range_reflect (fun i => W (2*(i:ℤ)+1+(t-H m))) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_range.mp hi
    congr 1
    unfold H
    omega
  change (∑ p ∈ P m, (W (t-p) - W (T m+H m-(t-p)))) = _
  rw [Finset.sum_sub_distrib, he, pSum m (fun z => W (z+(t-H m))), zero_add, hr]
  change con m W t - _ = _
  rw [conDef]
  abel

theorem conSym (m : ℕ) (f : ℤ → ℝ) (hf : ∀ t, f t = f (T m-t)) :
    GQ1.Sym (P m) (s m) (con m f) := by
  intro d
  have hs : (s m : ℤ) = T m := by simp [s,T]
  unfold con
  rw [hs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hf ((q:ℤ)+d-p)]
  congr 1
  abel

end
end GL3

namespace GL3
noncomputable section

theorem slide (m : ℕ) (F : ℤ → ℝ) (t : ℤ) :
    con m F t - con m F (t-2) =
    F t - F (t-2) + F (t-1) - F (t-1-H m) := by
  let G (i : ℕ) := F (t-(2*(i:ℤ)+1))
  have h : (∑ i ∈ Finset.range m, G i) + G m =
      (∑ i ∈ Finset.range m, G (i+1)) + G 0 := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ']
  have e (i : ℕ) : G (i+1) = F (t-2-(2*i+1)) := by
    unfold G
    congr 1
    omega
  have e₁ : G m = F (t-1-H m) := by unfold G H; congr 1; omega
  have e₀ : G 0 = F (t-1) := by simp [G]
  simp only [e, e₁, e₀] at h
  rw [conDef, conDef]
  unfold G at h
  linarith

theorem periodZero (m : ℕ) (hm : 2 ≤ m) (F : ℤ → ℝ)
    (he : ∀ t, -2 ≤ t → t < H m → con m F t = 0)
    (hp : ∀ t, -1 ≤ t → t < H m → F (t-H m) = F t)
    (z : ℤ) (hz : 0 ≤ z) (hz' : z < H m) : F z = 0 := by
  have hH : 4 ≤ H m := by unfold H; omega
  have step (t : ℤ) (h : 0 ≤ t) (h' : t < H m) : F (t-2) = F t := by
    have e := slide m F t
    rw [he t (by omega) h', he (t-2) (by omega) (by omega),
      hp (t-1) (by omega) (by omega)] at e
    linarith
  have back (t : ℤ) (ht : t < H m) (i : ℕ) (hi : -2 ≤ t-2*i) :
      F (t-2*i) = F t := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show t-2*(↑(i+1:ℕ):ℤ) = t-2*i-2 by omega,
        step _ (by omega) (by omega), ih (by omega)]
  have pair (t : ℤ) (ht : H m-2 ≤ t) (ht' : t < H m) :
      F t + (m:ℝ) * F (t-1) = 0 := by
    have h := he t (by omega) ht'
    rw [conDef] at h
    have ex : (∑ i ∈ Finset.range m, F (t-(2*i+1))) = (m:ℝ) * F (t-1) := by
      calc
        _ = ∑ _i ∈ Finset.range m, F (t-1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [show t-(2*(i:ℤ)+1)=t-1-2*i by omega]
          exact back _ (by omega) i (by unfold H at ht; omega)
        _ = _ := by simp
    rwa [ex] at h
  have h₁ := pair (H m-1) (by omega) (by omega)
  have h₂ := pair (H m-2) (by omega) (by omega)
  rw [show H m-1-1 = H m-2 by omega] at h₁
  rw [show H m-2-1 = H m-1-2 by omega, step (H m-1) (by omega) (by omega)] at h₂
  have hne : (m:ℝ)*m-1 ≠ 0 := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hz₁ : F (H m-1) = 0 := by
    apply (mul_eq_zero.mp (show ((m:ℝ)*m-1)*F (H m-1) = 0 by
      linear_combination (m:ℝ)*h₂ - h₁)).resolve_left hne
  have hz₂ : F (H m-2) = 0 := by simpa [hz₁] using h₂
  obtain ⟨i, hi⟩ : ∃ i : ℕ, z = H m-1-2*i ∨ z = H m-2-2*i := by
    exact ⟨((H m-1-z)/2).toNat, by omega⟩
  rcases hi with h | h
  · rw [h, back _ (by omega) i (by omega), hz₁]
  rw [h, back _ (by omega) i (by omega), hz₂]

end
end GL3

namespace GL3
noncomputable section
open scoped Classical

def band (m : ℕ) (t r : ℤ) : Prop :=
  (10*(m:ℤ) ≤ t ∧ t ≤ 10*m+2+r) ∨
  (30*(m:ℤ) ≤ t ∧ t ≤ 30*m+1+r) ∨
  (50*(m:ℤ)-1 ≤ t ∧ t ≤ 50*m+1+r)

def first (m : ℕ) (a : ℤ) : Prop :=
  a = 10*(m:ℤ) ∨ a = 30*(m:ℤ) ∨ a = 50*(m:ℤ)-1

def cut (m : ℕ) (W : ℤ → ℝ) (t : ℤ) :=
  if band m t 0 then K m W t else 0

theorem pb {m x : ℕ} (hm : 2 ≤ m) (hx : x ∈ P m) : x < 2*m := by
  rw [P, Finset.mem_insert, Finset.mem_image] at hx
  rcases hx with rfl|⟨i, hi, rfl⟩
  · omega
  rw [Finset.mem_range] at hi
  omega

theorem eb {m x : ℕ} (hm : 2 ≤ m) (hx : x ∈ E m) : band m x (H m-1) := by
  rcases Finset.mem_biUnion.mp hx with ⟨d,hd,hx⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  have h := pb hm hp
  simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
  unfold band H
  omega

variable {m : ℕ} (hm : 2 ≤ m) (w : ℕ → ℝ)

include hm in
theorem wzero (t : ℤ) (h : ¬ band m t (H m-1)) : GQ1.extW (E m) w t = 0 := by
  unfold GQ1.extW
  split
  · rename_i hx
    obtain ⟨x,hx,rfl⟩ := hx
    exact (h (eb hm hx)).elim
  rfl

include hm in
theorem kzero (t : ℤ) (h : ¬ band m t (H m)) : K m (GQ1.extW (E m) w) t = 0 := by
  unfold K
  have h₁ : ¬ band m t (H m-1) := by unfold band at *; omega
  have h₂ : ¬ band m (T m+H m-t) (H m-1) := by unfold band T at *; omega
  rw [wzero hm w _ h₁, wzero hm w _ h₂, sub_zero]

end
end GL3

namespace GL3
noncomputable section

def fold (m : ℕ) (g : ℤ → ℝ) (a t : ℤ) :=
  g (a+t) + g (a+t+H m) + g (a+t+2*H m)

theorem foldCon (m : ℕ) (g : ℤ → ℝ) (a t : ℤ) :
    con m (fold m g a) t = fold m (con m g) a t := by
  unfold fold con
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      abel
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    abel
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  abel

theorem foldPair {m : ℕ} (hm : 2 ≤ m) (w : ℕ → ℝ)
    (hs : GQ1.Sym (P m) (s m) (GQ1.extW (E m) w)) (a : ℤ) (ha : first m a)
    (z : ℤ) (h₁ : 0 ≤ z) (h₂ : z < H m) :
    K m (GQ1.extW (E m) w) (a+z) + K m (GQ1.extW (E m) w) (a+z+H m) = 0 := by
  let W := GQ1.extW (E m) w
  have he (t : ℤ) (ht : -2 ≤ t) (ht' : t < H m) :
      con m (fold m (K m W) a) t = 0 := by
    rw [foldCon, fold, core m W hs, core m W hs, core m W hs,
      show a+t+H m-H m = a+t by omega, show a+t+2*H m-H m = a+t+H m by omega]
    have z₁ : W (a+t-H m) = 0 := wzero hm w _ (by
      unfold band H; unfold H at ht'; unfold first at ha; omega)
    have z₂ : W (a+t+2*H m) = 0 := wzero hm w _ (by
      unfold band H; unfold H at ht'; unfold first at ha; omega)
    rw [z₁,z₂]
    abel
  have hz (t : ℤ) (ht : -1 ≤ t) (ht' : t < H m) :
      K m W (a+t+2*H m) = 0 := kzero hm w _ (by
    unfold band H; unfold H at ht'; unfold first at ha; omega)
  have hp (t : ℤ) (ht : -1 ≤ t) (ht' : t < H m) :
      fold m (K m W) a (t-H m) = fold m (K m W) a t := by
    have h0 : K m W (a+(t-H m)) = 0 := kzero hm w _ (by
      unfold band H; unfold H at ht'; unfold first at ha; omega)
    unfold fold
    rw [h0, hz t ht ht', zero_add, add_zero, show a+(t-H m)+H m=a+t by omega,
        show a+(t-H m)+2*H m=a+t+H m by omega]
  have h := periodZero m hm (fold m (K m W) a) he hp z h₁ h₂
  rwa [fold, hz z (by omega) h₂, add_zero] at h

end
end GL3

namespace GL3
noncomputable section

variable {m : ℕ} (hm : 2 ≤ m) (w : ℕ → ℝ)
    (hs : GQ1.Sym (P m) (s m) (GQ1.extW (E m) w))

include hm hs in
theorem pairAt (t : ℤ) (ht : band m t (H m)) (h' : ¬ band m (t-H m) 0) :
    K m (GQ1.extW (E m) w) t + K m (GQ1.extW (E m) w) (t+H m) = 0 := by
  obtain ⟨a,ha,hl,hu⟩ : ∃ a, first m a ∧ a ≤ t ∧ t < a+H m := by
    unfold band H at ht h'
    unfold first H
    rcases ht with h | h | h
    · exact ⟨10*m, .inl rfl, h.1, by omega⟩
    · exact ⟨30*m, .inr (.inl rfl), h.1, by omega⟩
    exact ⟨50*m-1, .inr (.inr rfl), h.1, by omega⟩
  simpa only [add_sub_cancel] using foldPair hm w hs a ha (t-a) (by omega) (by omega)

include hm hs in
theorem pairBase (t : ℤ) (h : band m t 0) : K m (GQ1.extW (E m) w) t + K m (GQ1.extW (E m) w) (t+H m) = 0 := by
  apply pairAt hm w hs
  · unfold band H at *
    omega
  unfold band H at *
  omega

include hm hs in
theorem delta (t : ℤ) : K m (GQ1.extW (E m) w) t = cut m (GQ1.extW (E m) w) t - cut m (GQ1.extW (E m) w) (t-H m) := by
  unfold cut
  split
  · rename_i ht
    rw [ite_eq_right (by unfold band H at *; omega), sub_zero]
  rename_i ht
  split
  · rename_i ht'
    have h := pairBase hm w hs _ ht'
    rw [sub_add_cancel] at h
    linarith
  rename_i ht'
  rw [sub_zero]
  by_cases h : band m t (H m)
  · have he := pairAt hm w hs t h ht'
    have h₁ : ¬ band m (t+H m) (H m) := by unfold band H at *; omega
    rwa [kzero hm w _ h₁, add_zero] at he
  exact kzero hm w _ h

include hm hs in
theorem cutSym (t : ℤ) : cut m (GQ1.extW (E m) w) t = cut m (GQ1.extW (E m) w) (T m-t) := by
  have e : band m (T m-t) 0 ↔ band m t 0 := by unfold band T; omega
  unfold cut
  rw [show band m (T m-t) 0 = band m t 0 from propext e]
  split
  · rename_i h
    have h' := pairBase hm w hs _ (e.mpr h)
    have eq : K m (GQ1.extW (E m) w) (T m-t+H m) = -K m (GQ1.extW (E m) w) t := by
      unfold K
      rw [show T m+H m-(T m-t+H m)=t by omega, show T m-t+H m=T m+H m-t by omega]
      abel
    rw [eq] at h'
    linarith
  rfl

include hm hs in
theorem deconv : (GQ1.extW (E m) w) = con m (cut m (GQ1.extW (E m) w)) := by
  have hsub (t : ℤ) : (GQ1.extW (E m) w) t - (GQ1.extW (E m) w) (t-H m) = con m (cut m (GQ1.extW (E m) w)) t - con m (cut m (GQ1.extW (E m) w)) (t-H m) := by
    rw [← core m (GQ1.extW (E m) w) hs]
    unfold con
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [delta hm w hs, show t-p-H m=t-H m-p by omega]
  have low (t : ℤ) (ht : t < 0) : (GQ1.extW (E m) w) t = con m (cut m (GQ1.extW (E m) w)) t := by
    rw [wzero hm w t (by unfold band; omega)]
    symm
    exact Finset.sum_eq_zero (fun p _ => ite_eq_right (by unfold band; omega))
  have h (n : ℕ) (t : ℤ) (ht : t < n) : (GQ1.extW (E m) w) t = con m (cut m (GQ1.extW (E m) w)) t := by
    induction n generalizing t with
    | zero => exact low t (by omega)
    | succ n ih =>
      have hh := ih (t-H m) (by unfold H; omega)
      linarith only [hsub t, hh]
  funext t
  exact h (t.toNat+1) t (by omega)

end
end GL3

namespace GL3
noncomputable section
open scoped Classical

def single (j : ℕ) (t : ℤ) : ℝ := if t = j then 1 else 0

def weights (m : ℕ) (a b c d : ℝ) (t : ℤ) :=
  a * (single (30*m) t + single (30*m+1) t) +
  b * (single (10*m) t + single (50*m+1) t) +
  c * (single (10*m+1) t + single (50*m) t) +
  d * (single (10*m+2) t + single (50*m-1) t)

theorem singleSum {m j : ℕ} (hj : j ∈ D m) (t : ℤ) :
    con m (single j) t = if ∃ x ∈ E m, t = (x:ℤ) then dot m j t.toNat else 0 := by
  by_cases h : ∃ p ∈ P m, t = (p:ℤ)+j
  · obtain ⟨p,hp,rfl⟩ := h
    have he : ∃ x ∈ E m, (p:ℤ)+j = x := by
      refine ⟨p+j, Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩, by omega⟩
    rw [ite_eq_left he]
    have ht : ((p:ℤ)+j).toNat = p+j := by omega
    unfold dot con
    rw [ht, ite_eq_left (show ∃ q ∈ P m, p+j=q+j from ⟨p,hp,rfl⟩)]
    rw [Finset.sum_eq_single_of_mem p hp]
    · exact ite_eq_left (by omega)
    intro q _ hq
    exact ite_eq_right (by omega)
  have hz : con m (single j) t = 0 := by
    refine Finset.sum_eq_zero fun p hp => ite_eq_right ?_
    intro eq
    exact h ⟨p,hp,by omega⟩
  rw [hz]
  split
  · rename_i hx
    obtain ⟨x,_,rfl⟩ := hx
    unfold dot
    rw [ite_eq_right]
    rintro ⟨p,hp,he⟩
    exact h ⟨p,hp,by omega⟩
  rfl

theorem weightSym {m : ℕ} (hm : 2 ≤ m) (a b c d : ℝ) (t : ℤ) :
    weights m a b c d t = weights m a b c d (T m-t) := by
  have swap (i j : ℕ) (h : (i:ℤ)+j=T m) :
      single i (T m-t) + single j (T m-t) = single i t + single j t := by
    unfold single
    split_ifs <;> first | omega | ring
  unfold weights
  rw [swap (30*m) (30*m+1) (by unfold T; omega),
      swap (10*m) (50*m+1) (by unfold T; omega),
      swap (10*m+1) (50*m) (by unfold T; omega),
      swap (10*m+2) (50*m-1) (by unfold T; omega)]

theorem conWeights (m : ℕ) (a b c d : ℝ) :
    con m (weights m a b c d) = GQ1.extW (E m) (comb m a b c d) := by
  funext t
  have eq (j : ℕ) (hj : j ∈ D m) :
      (∑ p ∈ P m, single j (t-p)) =
      if ∃ x ∈ E m, t = (x:ℤ) then dot m j t.toNat else 0 := singleSum hj t
  unfold con weights GQ1.extW comb
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [eq (30*m) (by simp [D]), eq (30*m+1) (by simp [D]), eq (10*m) (by simp [D]),
    eq (50*m+1) (by simp [D]), eq (10*m+1) (by simp [D]), eq (50*m) (by simp [D]),
    eq (10*m+2) (by simp [D]), eq (50*m-1) (by simp [D])]
  split
  · rfl
  simp

end
end GL3

namespace GL3
noncomputable section
open scoped Classical

theorem supported {m : ℕ} (hm : 2 ≤ m) (f : ℤ → ℝ)
    (hf : ∀ t, f t = f (T m-t)) (hz : ∀ t, ¬ band m t 0 → f t = 0) :
    ∃ a b c d : ℝ, f = weights m a b c d := by
  refine ⟨f ↑(30*m : ℕ), f ↑(10*m : ℕ), f ↑(10*m+1 : ℕ), f ↑(10*m+2 : ℕ), ?_⟩
  funext t
  have pair (i j : ℕ) (h : (i:ℤ)+j=T m) (hne : i ≠ j) :
      f i * (single i t + single j t) = if t = i ∨ t = j then f t else 0 := by
    unfold single
    by_cases hi : t = i
    · rw [ite_eq_left hi, ite_eq_right (show t ≠ j by omega), ite_eq_left (.inl hi), hi]
      ring
    by_cases hj : t = j
    · rw [ite_eq_right hi, ite_eq_left hj, ite_eq_left (.inr hj), zero_add, mul_one,
          hf t, show T m-t = i by omega]
    rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right (by omega), add_zero, mul_zero]
  unfold weights
  rw [pair (30*m) (30*m+1) (by unfold T; omega) (by omega),
      pair (10*m) (50*m+1) (by unfold T; omega) (by omega),
      pair (10*m+1) (50*m) (by unfold T; omega) (by omega),
      pair (10*m+2) (50*m-1) (by unfold T; omega) (by omega)]
  split_ifs <;> first | omega | simp only [add_zero, zero_add]
  exact hz t (by unfold band; omega)

theorem proven : property := by
  intro m hm w
  constructor
  · intro hs
    let W := GQ1.extW (E m) w
    obtain ⟨a,b,c,d,hh⟩ := supported hm (cut m W) (cutSym hm w hs)
      (fun _ h => ite_eq_right h)
    refine ⟨a,b,c,d,?_⟩
    have eq : W = GQ1.extW (E m) (comb m a b c d) :=
      (deconv hm w hs).trans ((congrArg (con m) hh).trans (conWeights m a b c d))
    intro x hx
    have he : ∃ y ∈ E m, (x:ℤ) = (y:ℤ) := ⟨x,hx,rfl⟩
    simpa only [W, GQ1.extW, ite_eq_left he, Int.toNat_natCast] using congrFun eq (x:ℤ)
  · rintro ⟨a,b,c,d,hw⟩
    have eq : GQ1.extW (E m) w = GQ1.extW (E m) (comb m a b c d) := by
      funext t
      unfold GQ1.extW
      split
      · rename_i h
        obtain ⟨x,hx,rfl⟩ := h
        simpa only [Int.toNat_natCast] using hw x hx
      rfl
    rw [eq, ← conWeights]
    exact conSym m _ (weightSym hm a b c d)

end
end GL3

namespace GQ1
open scoped Classical

theorem extWsum (E : Finset ℕ) (w : ℕ → ℝ) (z : ℤ) :
    extW E w z = ∑ x ∈ E, if z = (x:ℤ) then w x else 0 := by
  unfold extW
  split_ifs with h
  · obtain ⟨x,hx,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx (fun y _ hy =>
      ite_eq_right (by omega : (x:ℤ) ≠ (y:ℤ)))]
    simp
  · exact (Finset.sum_eq_zero (fun x hx => ite_eq_right (fun he => h ⟨x,hx,he⟩))).symm

private theorem sumAbs (E P : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (hd : 0 < d) :
    (∑ x ∈ E, ((P.filter fun p => Nat.dist p x = d).card:ℝ) * w x) =
    (∑ p ∈ P, extW E w ((p:ℤ)+d)) + (∑ p ∈ P, extW E w ((p:ℤ)+(-(d:ℤ)))) := by
  simp only [extWsum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := P)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_boole, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Nat.dist
  split_ifs <;> first | omega | simp

theorem balance {P Q E : Finset ℕ} {n s : ℕ} (hs : 0 < s)
    (hq : Q = P.image (fun x => x+s)) (hb : P ∪ Q ∪ E ⊆ Finset.Icc 0 n)
    (w : ℕ → ℝ) :
    (∀ d ∈ Finset.Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0) ↔ Sym P s (extW E w) := by
  subst Q
  let r (z : ℤ) := ∑ p ∈ P, extW E w ((p:ℤ) + z)
  have sh (z : ℤ) :
      ∑ q ∈ P.image (fun x => x+s), extW E w ((q:ℤ) + z) = r (s+z) := by
    rw [Finset.sum_image (fun _ _ _ _ eq => Nat.add_right_cancel eq)]
    simp only [r, Nat.cast_add, add_assoc]
  have expr (d : ℕ) (hd : 0 < d) :
      (∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      (((P.image fun x => x+s).filter fun q => Nat.dist q x = d).card:ℝ)) * w x)
      = r d + r (-d) - (r (s + (d:ℤ)) + r (s - (d:ℤ))) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sumAbs E P w hd, sumAbs E _ w hd, sh, sh, sub_eq_add_neg (s:ℤ)]
  constructor
  · intro hh
    have pos (d : ℕ) (hd : 0 < d) : r d = r (s-(d:ℤ)) := by
      suffices ∀ k : ℕ, ∀ j : ℕ, 0 < j → n < j+k → r j = r (s-(j:ℤ)) by
        exact this n d hd (by omega)
      intro k
      induction k with
      | zero =>
        intro j _ hj
        have zero (z : ℤ) (hz : ∀ p ∈ P, ∀ x ∈ E, (p:ℤ)+z ≠ (x:ℤ)) : r z = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          unfold extW
          exact ite_eq_right (fun ⟨x,hx,he⟩ => hz p hp x hx he)
        rw [zero j, zero (s-(j:ℤ))]
        · intro p hp x _
          have := (Finset.mem_Icc.mp (hb (Finset.mem_union_left _
            (Finset.mem_union_right P (Finset.mem_image_of_mem (fun x => x+s) hp))))).2
          omega
        · intro p _ x hx
          have := (Finset.mem_Icc.mp (hb (Finset.mem_union_right _ hx))).2
          omega
      | succ k ih =>
        intro j hj hle
        by_cases l : j ≤ n
        · have eq := hh j (Finset.mem_Icc.mpr ⟨hj,l⟩)
          rw [expr j hj] at eq
          have eq' := ih (s+j) (by omega) (by omega)
          rw [Nat.cast_add, show (s:ℤ) - (s + (j:ℤ)) = -(j:ℤ) by omega] at eq'
          linarith
        exact ih j hj (by omega)
    intro z
    change r z = r (s-z)
    by_cases hz : 0 < z
    · simpa [Int.toNat_of_nonneg (le_of_lt hz)] using pos z.toNat (by omega)
    have h : 0 < (s:ℤ)-z := by omega
    simpa [Int.toNat_of_nonneg (le_of_lt h)] using (pos ((s:ℤ)-z).toNat (by omega)).symm
  · intro hv d hd
    rw [expr d (Finset.mem_Icc.mp hd).1]
    change ∀ z : ℤ, r z = r (s-z) at hv
    rw [hv d, hv (-(d:ℤ)), sub_neg_eq_add, add_comm, sub_self]

end GQ1

namespace GL3
open scoped Classical

theorem blocks {m : ℕ} (hm : 2 ≤ m) :
    P m ∪ ((P m).image fun x => x+s m) ∪ E m ⊆ Finset.Icc 0 (63*m) ∧
    Disjoint (P m) ((P m).image fun x => x+s m) ∧
    Disjoint (P m ∪ ((P m).image fun x => x+s m)) (E m) := by
  have sep (x : ℕ) (hx : x ∈ E m) : 10*m ≤ x ∧ x ≤ 52*m := by
    have h := eb hm hx
    unfold band H at h
    omega
  have un (x : ℕ) (hx : x ∈ P m ∪ ((P m).image fun y => y+s m)) :
      x < 2*m ∨ 60*m < x ∧ x ≤ 62*m := by
    rcases Finset.mem_union.mp hx with h|h
    · exact .inl (pb hm h)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have := pb hm hi
    unfold s
    omega
  refine ⟨?_,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩
  · intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with h|h
    · have := un x h
      omega
    have := sep x h
    omega
  · intro x hx h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have := pb hm hx
    unfold s at this
    omega
  · intro x hx h
    have := un x hx
    have := sep x h
    omega

theorem dot_eq (m j x : ℕ) :
    dot m j x = if x=j ∨ (j<x ∧ x<j+2*m ∧ (x-j) % 2=1) then 1 else 0 := by
  have h : (∃ p ∈ P m, x=p+j) ↔ x=j ∨ (j<x ∧ x<j+2*m ∧ (x-j) % 2=1) := by
    simp only [P,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨p,hp,hx⟩
      rcases hp with z|⟨i,hi,he⟩ <;> omega
    · rintro (he|hp)
      · exact ⟨0,.inl rfl,by omega⟩
      exact ⟨x-j,.inr ⟨(x-j)/2,by omega,by omega⟩,by omega⟩
  simp only [dot,h]

theorem scoreComb (m : ℕ) (a b c d : ℝ) :
    ∑ x ∈ E m, comb m a b c d x = 2*(m+1:ℝ)*(a+b+c+d) := by
  have cp : (P m).card = m+1 := by
    have hz : 0 ∉ (Finset.range m).image (fun i => 2*i+1) := by
      simp
    rw [P,Finset.card_insert_of_notMem hz,Finset.card_image_of_injective _ (by
      intro i j e
      dsimp only at e
      omega),Finset.card_range]
  have one (j : ℕ) (hj : j ∈ D m) : ∑ x ∈ E m, dot m j x = (m+1:ℝ) := by
    have eq : (E m).filter (fun x => ∃ p ∈ P m, x=p+j) = (P m).image (fun p => p+j) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨_,p,hp,rfl⟩
        exact ⟨p,hp,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image_of_mem _ hp⟩,p,hp,rfl⟩
    unfold dot
    rw [Finset.sum_boole,eq,Finset.card_image_of_injective _ (fun _ _ he =>
      Nat.add_right_cancel he),cp]
    simp
  simp only [comb, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [one _ (by simp [D] : 30*m ∈ D m),one _ (by simp [D] : 30*m+1 ∈ D m),
    one _ (by simp [D] : 10*m ∈ D m),one _ (by simp [D] : 10*m+1 ∈ D m),
    one _ (by simp [D] : 10*m+2 ∈ D m),one _ (by simp [D] : 50*m ∈ D m),
    one _ (by simp [D] : 50*m+1 ∈ D m),one _ (by simp [D] : 50*m-1 ∈ D m)]
  ring

end GL3

namespace GL3
open scoped Classical

theorem mark0 {m : ℕ} (hm : 2 ≤ m) (a b c d : ℝ) :
    30*m ∈ E m ∧ comb m a b c d (30*m) = a := by
  constructor
  · refine Finset.mem_biUnion.mpr ⟨30*m,by simp [D],Finset.mem_image.mpr ⟨(30*m)-(30*m),?_,by omega⟩⟩
    simp only [P,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
    exact .inl (by omega)
  · unfold comb
    rw [dot_eq m (30*m) (30*m), ite_eq_left (by omega)]
    rw [dot_eq m (30*m+1) (30*m), ite_eq_right (by omega)]
    rw [dot_eq m (10*m) (30*m), ite_eq_right (by omega)]
    rw [dot_eq m (50*m+1) (30*m), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+1) (30*m), ite_eq_right (by omega)]
    rw [dot_eq m (50*m) (30*m), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+2) (30*m), ite_eq_right (by omega)]
    rw [dot_eq m (50*m-1) (30*m), ite_eq_right (by omega)]
    ring

theorem mark1 {m : ℕ} (hm : 2 ≤ m) (a b c d : ℝ) :
    30*m+1 ∈ E m ∧ comb m a b c d (30*m+1) = 2*a := by
  constructor
  · refine Finset.mem_biUnion.mpr ⟨30*m,by simp [D],Finset.mem_image.mpr ⟨(30*m+1)-(30*m),?_,by omega⟩⟩
    simp only [P,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
    exact .inr ⟨((30*m+1)-(30*m))/2, by omega, by omega⟩
  · unfold comb
    rw [dot_eq m (30*m) (30*m+1), ite_eq_left (by omega)]
    rw [dot_eq m (30*m+1) (30*m+1), ite_eq_left (by omega)]
    rw [dot_eq m (10*m) (30*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (50*m+1) (30*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+1) (30*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (50*m) (30*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+2) (30*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (50*m-1) (30*m+1), ite_eq_right (by omega)]
    ring

theorem mark2 {m : ℕ} (hm : 2 ≤ m) (a b c d : ℝ) :
    10*m ∈ E m ∧ comb m a b c d (10*m) = b := by
  constructor
  · refine Finset.mem_biUnion.mpr ⟨10*m,by simp [D],Finset.mem_image.mpr ⟨(10*m)-(10*m),?_,by omega⟩⟩
    simp only [P,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
    exact .inl (by omega)
  · unfold comb
    rw [dot_eq m (30*m) (10*m), ite_eq_right (by omega)]
    rw [dot_eq m (30*m+1) (10*m), ite_eq_right (by omega)]
    rw [dot_eq m (10*m) (10*m), ite_eq_left (by omega)]
    rw [dot_eq m (50*m+1) (10*m), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+1) (10*m), ite_eq_right (by omega)]
    rw [dot_eq m (50*m) (10*m), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+2) (10*m), ite_eq_right (by omega)]
    rw [dot_eq m (50*m-1) (10*m), ite_eq_right (by omega)]
    ring

theorem mark3 {m : ℕ} (hm : 2 ≤ m) (a b c d : ℝ) :
    10*m+4 ∈ E m ∧ comb m a b c d (10*m+4) = c := by
  constructor
  · refine Finset.mem_biUnion.mpr ⟨10*m+1,by simp [D],Finset.mem_image.mpr ⟨(10*m+4)-(10*m+1),?_,by omega⟩⟩
    simp only [P,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
    exact .inr ⟨((10*m+4)-(10*m+1))/2, by omega, by omega⟩
  · unfold comb
    rw [dot_eq m (30*m) (10*m+4), ite_eq_right (by omega)]
    rw [dot_eq m (30*m+1) (10*m+4), ite_eq_right (by omega)]
    rw [dot_eq m (10*m) (10*m+4), ite_eq_right (by omega)]
    rw [dot_eq m (50*m+1) (10*m+4), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+1) (10*m+4), ite_eq_left (by omega)]
    rw [dot_eq m (50*m) (10*m+4), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+2) (10*m+4), ite_eq_right (by omega)]
    rw [dot_eq m (50*m-1) (10*m+4), ite_eq_right (by omega)]
    ring

theorem mark4 {m : ℕ} (hm : 2 ≤ m) (a b c d : ℝ) :
    12*m+1 ∈ E m ∧ comb m a b c d (12*m+1) = d := by
  constructor
  · refine Finset.mem_biUnion.mpr ⟨10*m+2,by simp [D],Finset.mem_image.mpr ⟨(12*m+1)-(10*m+2),?_,by omega⟩⟩
    simp only [P,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
    exact .inr ⟨((12*m+1)-(10*m+2))/2, by omega, by omega⟩
  · unfold comb
    rw [dot_eq m (30*m) (12*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (30*m+1) (12*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (10*m) (12*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (50*m+1) (12*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+1) (12*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (50*m) (12*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+2) (12*m+1), ite_eq_left (by omega)]
    rw [dot_eq m (50*m-1) (12*m+1), ite_eq_right (by omega)]
    ring

theorem mark5 {m : ℕ} (hm : 2 ≤ m) (a b c d : ℝ) :
    10*m+1 ∈ E m ∧ comb m a b c d (10*m+1) = b+c := by
  constructor
  · refine Finset.mem_biUnion.mpr ⟨10*m,by simp [D],Finset.mem_image.mpr ⟨(10*m+1)-(10*m),?_,by omega⟩⟩
    simp only [P,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
    exact .inr ⟨((10*m+1)-(10*m))/2, by omega, by omega⟩
  · unfold comb
    rw [dot_eq m (30*m) (10*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (30*m+1) (10*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (10*m) (10*m+1), ite_eq_left (by omega)]
    rw [dot_eq m (50*m+1) (10*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+1) (10*m+1), ite_eq_left (by omega)]
    rw [dot_eq m (50*m) (10*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+2) (10*m+1), ite_eq_right (by omega)]
    rw [dot_eq m (50*m-1) (10*m+1), ite_eq_right (by omega)]
    ring

theorem mark6 {m : ℕ} (hm : 2 ≤ m) (a b c d : ℝ) :
    10*m+2 ∈ E m ∧ comb m a b c d (10*m+2) = c+d := by
  constructor
  · refine Finset.mem_biUnion.mpr ⟨10*m+1,by simp [D],Finset.mem_image.mpr ⟨(10*m+2)-(10*m+1),?_,by omega⟩⟩
    simp only [P,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
    exact .inr ⟨((10*m+2)-(10*m+1))/2, by omega, by omega⟩
  · unfold comb
    rw [dot_eq m (30*m) (10*m+2), ite_eq_right (by omega)]
    rw [dot_eq m (30*m+1) (10*m+2), ite_eq_right (by omega)]
    rw [dot_eq m (10*m) (10*m+2), ite_eq_right (by omega)]
    rw [dot_eq m (50*m+1) (10*m+2), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+1) (10*m+2), ite_eq_left (by omega)]
    rw [dot_eq m (50*m) (10*m+2), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+2) (10*m+2), ite_eq_left (by omega)]
    rw [dot_eq m (50*m-1) (10*m+2), ite_eq_right (by omega)]
    ring

theorem mark7 {m : ℕ} (hm : 2 ≤ m) (a b c d : ℝ) :
    10*m+3 ∈ E m ∧ comb m a b c d (10*m+3) = b+d := by
  constructor
  · refine Finset.mem_biUnion.mpr ⟨10*m,by simp [D],Finset.mem_image.mpr ⟨(10*m+3)-(10*m),?_,by omega⟩⟩
    simp only [P,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
    exact .inr ⟨((10*m+3)-(10*m))/2, by omega, by omega⟩
  · unfold comb
    rw [dot_eq m (30*m) (10*m+3), ite_eq_right (by omega)]
    rw [dot_eq m (30*m+1) (10*m+3), ite_eq_right (by omega)]
    rw [dot_eq m (10*m) (10*m+3), ite_eq_left (by omega)]
    rw [dot_eq m (50*m+1) (10*m+3), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+1) (10*m+3), ite_eq_right (by omega)]
    rw [dot_eq m (50*m) (10*m+3), ite_eq_right (by omega)]
    rw [dot_eq m (10*m+2) (10*m+3), ite_eq_left (by omega)]
    rw [dot_eq m (50*m-1) (10*m+3), ite_eq_right (by omega)]
    ring

end GL3

namespace GL3

theorem bitDot (m j x : ℕ) : dot m j x = 0 ∨ dot m j x = 1 := by
  unfold dot
  split <;> simp

theorem twoDot (m j x : ℕ) :
    0 ≤ dot m j x + dot m (j+1) x ∧ dot m j x + dot m (j+1) x ≤ 2 := by
  rcases bitDot m j x with h | h <;> rcases bitDot m (j+1) x with h' | h' <;>
    rw [h,h'] <;> norm_num

theorem threeDot (m j x : ℕ) :
    0 ≤ dot m j x + dot m (j+1) x + dot m (j+2) x ∧
    dot m j x + dot m (j+1) x + dot m (j+2) x ≤ 2 := by
  rw [dot_eq,dot_eq,dot_eq]
  split_ifs <;> first | omega | norm_num

theorem limits {m : ℕ} (hm : 2 ≤ m) (x : ℕ) (hx : x ∈ E m) :
    (comb m 0 1 0 0 x = 0 ∨ comb m 0 1 0 0 x = 1) ∧
    (comb m 0 0 1 0 x = 0 ∨ comb m 0 0 1 0 x = 1) ∧
    (comb m 0 0 0 1 x = 0 ∨ comb m 0 0 0 1 x = 1) ∧
    comb m 0 1 0 0 x + comb m 0 0 1 0 x + comb m 0 0 0 1 x ≤ 2 ∧
    0 ≤ comb m (1/2) (1/2) (1/2) (1/2) x ∧ comb m (1/2) (1/2) (1/2) (1/2) x ≤ 1 := by
  have off (j : ℕ) (h : x < j ∨ j + 2*m ≤ x) : dot m j x = 0 := by
    rw [dot_eq, ite_eq_right (by omega)]
  have he := eb hm hx
  unfold band H at he
  unfold comb
  rcases he with h | h | h
  · rw [off (30*m) (by omega),off (30*m+1) (by omega),off (50*m+1) (by omega),
        off (50*m) (by omega),off (50*m-1) (by omega)]
    simp only [mul_zero, zero_mul, one_mul, add_zero, zero_add]
    obtain ⟨lo,hi⟩ := threeDot m (10*m) x
    refine ⟨bitDot _ _ _,bitDot _ _ _,bitDot _ _ _,hi,?_,?_⟩ <;> linarith
  · rw [off (10*m) (by omega),off (10*m+1) (by omega),off (10*m+2) (by omega),
        off (50*m+1) (by omega),off (50*m) (by omega),off (50*m-1) (by omega)]
    simp only [mul_zero,zero_mul,add_zero]
    obtain ⟨lo,hi⟩ := twoDot m (30*m) x
    refine ⟨.inl trivial,.inl trivial,.inl trivial,?_,?_,?_⟩ <;> linarith
  rw [off (30*m) (by omega),off (30*m+1) (by omega),off (10*m) (by omega),
      off (10*m+1) (by omega),off (10*m+2) (by omega)]
  simp only [mul_zero, zero_mul, one_mul, add_zero, zero_add]
  have ht := threeDot m (50*m-1) x
  rw [show 50*m-1+1 = 50*m by omega, show 50*m-1+2 = 50*m+1 by omega] at ht
  obtain ⟨lo,hi⟩ := ht
  refine ⟨bitDot _ _ _,bitDot _ _ _,bitDot _ _ _,?_,?_,?_⟩ <;> linarith

end GL3

namespace GL3

noncomputable def mask (W : Finset ℕ) (x : ℕ) : ℝ := if x ∈ W then 1 else 0
def allowed (m : ℕ) (W : Finset ℕ) := W ⊆ E m ∧
  ∃ a b c d : ℝ, ∀ x ∈ E m, mask W x = comb m a b c d x

theorem maskSum {m : ℕ} {W : Finset ℕ} (hw : W ⊆ E m) :
    ∑ x ∈ E m, mask W x = (W.card:ℝ) := by
  have h : (E m).filter (fun x => x ∈ W) = W := by
    ext x
    exact Finset.mem_filter.trans ⟨fun g => g.2, fun g => ⟨hw g,g⟩⟩
  unfold mask
  rw [Finset.sum_boole, h]

end GL3

namespace GL3

theorem build {m : ℕ} (hm : 2 ≤ m) (F : Finset (Finset ℕ))
    (hF : ∀ W, W ∈ F ↔ W.Nonempty ∧ allowed m W) :
    (∃ W, allowed m W ∧ (W.card:ℝ) = 2*((m:ℝ)+1)) ∧
    ∃ z : Finset ℕ → ℝ, ((∀ W ∈ F, 0 ≤ z W) ∧
    (∀ x ∈ E m, (∑ W ∈ F, if x ∈ W then z W else 0) ≤ 1)) ∧
    (∑ W ∈ F, z W * (W.card:ℝ)) = 3*((m:ℝ)+1) := by
  classical
  have pick (b c d : ℝ) (hs : b+c+d=1)
      (hb : ∀ x ∈ E m, comb m 0 b c d x = 0 ∨ comb m 0 b c d x = 1) :
      ∃ W ∈ F, (W.card:ℝ) = 2*((m:ℝ)+1) ∧
        ∀ x ∈ E m, mask W x = comb m 0 b c d x := by
    let W := (E m).filter (fun x => comb m 0 b c d x = 1)
    have sub : W ⊆ E m := Finset.filter_subset _ _
    have eq (x : ℕ) (hx : x ∈ E m) : mask W x = comb m 0 b c d x := by
      unfold mask W
      rcases hb x hx with h | h <;> simp [hx,h]
    have card : (W.card:ℝ) = 2*((m:ℝ)+1) := by
      rw [← maskSum sub, Finset.sum_congr rfl eq, scoreComb, zero_add, hs, mul_one]
    have ne : W.Nonempty := by
      apply Finset.card_pos.mp
      have hp : 0 < (W.card:ℝ) := by rw [card]; positivity
      exact_mod_cast hp
    exact ⟨W,(hF W).mpr ⟨ne,sub,0,b,c,d,eq⟩,card,eq⟩
  obtain ⟨A,hA,cA,eA⟩ := pick 1 0 0 (by norm_num) (fun x hx => (limits hm x hx).1)
  obtain ⟨B,hB,cB,eB⟩ := pick 0 1 0 (by norm_num) (fun x hx => (limits hm x hx).2.1)
  obtain ⟨C,hC,cC,eC⟩ := pick 0 0 1 (by norm_num) (fun x hx => (limits hm x hx).2.2.1)
  let z (W : Finset ℕ) : ℝ :=
    (if W = A then 1/2 else 0) + (if W = B then 1/2 else 0) + (if W = C then 1/2 else 0)
  have lin (f : Finset ℕ → ℝ) :
      (∑ W ∈ F, z W * f W) = (1/2)*f A + (1/2)*f B + (1/2)*f C := by
    have one (U : Finset ℕ) (hU : U ∈ F) :
        (∑ W ∈ F, (if W = U then 1/2 else 0) * f W) = (1/2)*f U := by
      rw [Finset.sum_eq_single_of_mem U hU]
      · simp
      intro W _ hn
      simp [hn]
    simp only [z,add_mul,Finset.sum_add_distrib,one A hA,one B hB,one C hC]
  refine ⟨⟨A,((hF A).mp hA).2,cA⟩,z,⟨?_,?_⟩,?_⟩
  · intro W _
    dsimp only [z]
    split_ifs <;> norm_num
  · intro x hx
    have eq : (∑ W ∈ F, if x ∈ W then z W else 0) = ∑ W ∈ F, z W * mask W x := by
      refine Finset.sum_congr rfl fun W _ => ?_
      unfold mask
      split <;> simp
    rw [eq,lin (fun W => mask W x),eA x hx,eB x hx,eC x hx]
    linarith only [(limits hm x hx).2.2.2.1]
  rw [lin (fun W => (W.card:ℝ)),cA,cB,cC]
  ring

end GL3

namespace GL3

noncomputable def coeffGL (m d x : ℕ) : ℝ :=
  (((P m).filter fun p => Nat.dist p x = d).card:ℝ) -
  ((((P m).image fun y => y+s m).filter fun q => Nat.dist q x = d).card:ℝ)

theorem eqComb {m : ℕ} (hm : 2 ≤ m) (w : ℕ → ℝ) :
    (∀ d ∈ Finset.Icc 1 (63*m), ∑ x ∈ E m, coeffGL m d x * w x = 0) ↔
      ∃ a b c d : ℝ, ∀ x ∈ E m, w x = comb m a b c d x := by
  have hs : 0 < s m := Nat.succ_pos _
  exact (GQ1.balance hs rfl (blocks hm).1 w).trans (proven m hm w)

theorem legal_iff {m : ℕ} (hm : 2 ≤ m) (W : Finset ℕ) :
    (W ⊆ E m ∧ ∀ d ∈ Finset.Icc 1 (63*m), ∑ x ∈ W, coeffGL m d x = 0) ↔
    allowed m W := by
  have he (hw : W ⊆ E m) (d : ℕ) :
      (∑ x ∈ E m, coeffGL m d x * mask W x) = ∑ x ∈ W, coeffGL m d x := by
    have hf : (E m).filter (fun x => x ∈ W) = W := by
      ext x
      exact Finset.mem_filter.trans ⟨fun g => g.2, fun g => ⟨hw g,g⟩⟩
    calc
      _ = ∑ x ∈ E m, if x ∈ W then coeffGL m d x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold mask
        split <;> simp
      _ = _ := by rw [← Finset.sum_filter, hf]
  constructor
  · rintro ⟨hw,h⟩
    exact ⟨hw,(eqComb hm _).mp (fun d hd => (he hw d).trans (h d hd))⟩
  · rintro ⟨hw,h⟩
    exact ⟨hw,fun d hd => (he hw d).symm.trans ((eqComb hm _).mpr h d hd)⟩

theorem fracLower {m : ℕ} (hm : 2 ≤ m) :
    ∃ w : ℕ → ℝ, ((∀ x ∈ E m, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ d ∈ Finset.Icc 1 (63*m), ∑ x ∈ E m, coeffGL m d x * w x = 0)) ∧
      (∑ x ∈ E m, w x) = 4*((m:ℝ)+1) := by
  refine ⟨comb m (1/2) (1/2) (1/2) (1/2),⟨?_,?_⟩,?_⟩
  · exact fun x hx => (limits hm x hx).2.2.2.2
  · exact (eqComb hm _).mpr ⟨1/2,1/2,1/2,1/2,fun _ _ => rfl⟩
  · rw [scoreComb]
    ring

theorem glueValue {m : ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ W, W ∈ F ↔ W.Nonempty ∧ allowed m W) (z : Finset ℕ → ℝ) :
    (∑ W ∈ F, z W * ((W ∩ E m).card:ℝ)) = ∑ W ∈ F, z W * (W.card:ℝ) := by
  apply Finset.sum_congr rfl
  intro W hw
  rw [Finset.inter_eq_left.mpr (((hF W).mp hw).2.1)]

end GL3

namespace GL3
open scoped Classical

theorem fractional {m : ℕ} (hm : 2 ≤ m) (w : ℕ → ℝ)
    (hw : ∀ x ∈ E m, 0 ≤ w x ∧ w x ≤ 1)
    (rep : ∃ a b c d : ℝ, ∀ x ∈ E m, w x = comb m a b c d x) :
    (∑ x ∈ E m, w x) ≤ 4*((m:ℝ)+1) := by
  obtain ⟨a,b,c,d,he⟩ := rep
  have cap (x : ℕ) (u : ℝ) (h : x ∈ E m ∧ comb m a b c d x = u) : u ≤ 1 :=
    (h.2.symm.trans (he x h.1).symm).le.trans (hw _ h.1).2
  rw [Finset.sum_congr rfl he,scoreComb]
  have h : a+b+c+d ≤ 2 := by
    linarith only [cap _ _ (mark1 hm a b c d),cap _ _ (mark5 hm a b c d),
      cap _ _ (mark6 hm a b c d),cap _ _ (mark7 hm a b c d)]
  nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ m+1 by positivity)]

theorem integerMax {m : ℕ} (hm : 2 ≤ m) {W : Finset ℕ} (hw : allowed m W) :
    (W.card:ℝ) ≤ 2*((m:ℝ)+1) ∧ (W.card:ℝ) =
      (mask W (10*m+1)+mask W (10*m+2)+mask W (10*m+3))*((m:ℝ)+1) := by
  obtain ⟨hsub,a,b,c,d,he⟩ := hw
  have bin (x : ℕ) (u : ℝ) (h : x ∈ E m ∧ comb m a b c d x = u) : u = 0 ∨ u = 1 := by
    rw [← h.2,← he x h.1]
    unfold mask
    split <;> simp
  have cap (x : ℕ) (u : ℝ) (h : x ∈ E m ∧ comb m a b c d x = u) : u ≤ 1 := by
    rcases bin x u h with e|e <;> simp [e]
  have ha : a = 0 := (bin _ _ (mark0 hm a b c d)).resolve_right (by
    linarith only [cap _ _ (mark1 hm a b c d)])
  have le : b+c+d ≤ 1 := by
    rcases bin _ _ (mark2 hm a b c d) with hb|hb
    · linarith only [hb, cap _ _ (mark6 hm a b c d)]
    · linarith only [hb, cap _ _ (mark5 hm a b c d),cap _ _ (mark7 hm a b c d)]
  rw [← maskSum hsub,Finset.sum_congr rfl he,scoreComb]
  constructor
  · rw [ha,zero_add]
    exact (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2*(m+1))).trans_eq
      (mul_one _)
  rw [he _ (mark5 hm a b c d).1,he _ (mark6 hm a b c d).1,he _ (mark7 hm a b c d).1,
    (mark5 hm a b c d).2,(mark6 hm a b c d).2,(mark7 hm a b c d).2,ha]
  ring

theorem packMax {m : ℕ} (hm : 2 ≤ m) (F : Finset (Finset ℕ))
    (hF : ∀ W, W ∈ F ↔ W.Nonempty ∧ allowed m W)
    (z : Finset ℕ → ℝ) (hz : ∀ x ∈ E m, (∑ W ∈ F, if x ∈ W then z W else 0) ≤ 1) :
    (∑ W ∈ F, z W * (W.card:ℝ)) ≤ 3*((m:ℝ)+1) := by
  have point (x : ℕ) (hx : x ∈ E m) : (∑ W ∈ F, z W * mask W x) ≤ 1 := by
    simpa only [mask,mul_ite,mul_one,mul_zero] using hz x hx
  have h : (∑ W ∈ F, z W * (W.card:ℝ)) =
      (∑ W ∈ F, z W*(mask W (10*m+1)+mask W (10*m+2)+mask W (10*m+3))) *
      ((m:ℝ)+1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [(integerMax hm ((hF W).mp hW).2).2, mul_assoc]
  rw [h]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [mul_add, Finset.sum_add_distrib]
  linarith only [point _ (mark5 hm 0 0 0 0).1, point _ (mark6 hm 0 0 0 0).1,
    point _ (mark7 hm 0 0 0 0).1]

end GL3

theorem Conjectures.TriangleLogSaving.Gl03 : (open scoped Classical in
∀ m : ℕ, 2 ≤ m →
let n := 63*m
let P := insert 0 ((Finset.range m).image fun i => 2*i+1)
let s := 60*m+1
let Q := P.image fun x => x+s
let D : Finset ℕ := {30*m,30*m+1,10*m,10*m+1,10*m+2,50*m+1,50*m,50*m-1}
let E := D.biUnion fun d => P.image (fun x => x+d)
let B := E
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
P ∪ Q ∪ E ⊆ Finset.Icc 0 n ∧ Disjoint P Q ∧ Disjoint (P ∪ Q) E ∧
  opt E (4*((m:ℝ)+1)) (3*((m:ℝ)+1)) (2*((m:ℝ)+1))) := by
  classical
  intro m hm n P s Q D E B M J opt
  obtain ⟨hs,hpq,hsep⟩ := GL3.blocks hm
  refine ⟨hs,hpq,hsep,?_⟩
  unfold opt
  intro valid legal family pack value val
  have he (W : Finset ℕ) : legal W ↔ GL3.allowed m W := GL3.legal_iff hm W
  have hF (W : Finset ℕ) : W ∈ family ↔ W.Nonempty ∧ GL3.allowed m W := by
    unfold family
    rw [Finset.mem_filter, Finset.mem_powerset, he]
    exact ⟨And.right, fun h => ⟨h.2.1,h⟩⟩
  have hval (w : ℕ → ℝ) : val w = ∑ x ∈ GL3.E m, w x := by
    change (∑ x ∈ E ∩ E, w x) = _
    rw [Finset.inter_self]
    rfl
  have hzval (z : Finset ℕ → ℝ) :
      value z = ∑ W ∈ family, z W * (W.card:ℝ) := GL3.glueValue hF z
  obtain ⟨⟨W,hw,hcw⟩,z,hz,hcz⟩ := GL3.build hm family hF
  refine ⟨?_,?_,⟨z,hz,(hzval z).trans hcz⟩,?_,?_,?_⟩
  · obtain ⟨w,hv,hsum⟩ := GL3.fracLower hm
    exact ⟨w,hv,(hval w).trans hsum⟩
  · intro w hv
    rw [hval]
    exact GL3.fractional hm w hv.1 ((GL3.eqComb hm w).mp hv.2)
  · intro z' hz'
    rw [hzval]
    exact GL3.packMax hm family hF z' hz'.2
  · refine ⟨W,(he W).mpr hw,?_⟩
    rw [Finset.inter_eq_left.mpr (show W ⊆ B from hw.1)]
    exact hcw
  · intro U hu
    have ha := (he U).mp hu
    rw [Finset.inter_eq_left.mpr (show U ⊆ B from ha.1)]
    exact (GL3.integerMax hm ha).1
