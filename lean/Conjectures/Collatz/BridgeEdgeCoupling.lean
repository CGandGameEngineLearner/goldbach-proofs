import Mathlib

theorem Conjectures.Collatz.BridgeEdgeCoupling : (by
  classical
  exact (∀ (I J : Finset ℕ) (p q : ℕ → ℝ) (r s : ℕ → ℕ) (E : ℕ → ℕ → Prop), (∀ i ∈ I, 0 < p i) → (∀ j ∈ J, 0 < q j) → (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 → let g : ℕ → ℝ := fun t => ∑ i ∈ I, if r i = t then p i else 0; (∀ t : ℕ, g t = ∑ j ∈ J, if s j = t then q j else 0) → let P : ℕ → ℕ → ℝ := fun i j => if r i = s j then p i * q j / g (r i) else 0; let B : ℕ → ℕ → ℝ := fun i j => if E i j then P i j else 0; let d : ℕ → ℝ := fun i => (∑ j ∈ J, B i j) / p i; let e : ℕ → ℝ := fun j => (∑ i ∈ I, B i j) / q j; let m := ∑ i ∈ I, ∑ j ∈ J, B i j; let V := (∑ i ∈ I, p i * (d i) ^ 2) + (∑ j ∈ J, q j * (e j) ^ 2); 0 < m → ∃ Q : ℕ → ℕ → ℝ, (∀ i ∈ I, (∑ j ∈ J, Q i j) = p i) ∧ (∀ j ∈ J, (∑ i ∈ I, Q i j) = q j) ∧ (∀ i ∈ I, ∀ j ∈ J, 0 ≤ Q i j ∧ m * Q i j ≤ 2 * P i j ∧ (¬ E i j → 2 * Q i j ≤ 3 * P i j)) ∧ m ^ 2 ≤ 2 * (m ^ 2 + V) * (∑ i ∈ I, ∑ j ∈ J, if E i j then Q i j else 0))) := by
  classical
  intro I J p q r s E hp hq hp1 hq1 g hg P B d e m V hm
  have hgR (i : ℕ) (hi : i∈I) : 0<g (r i) := by
    have h := Finset.single_le_sum (f := fun a => if r a=r i then p a else 0)
      (fun a ha => by split <;> [exact (hp a ha).le; rfl]) hi
    simpa [g] using (show p i≤g (r i) from by simpa [g] using h) |>.trans_lt' (hp i hi)
  have hgS (j : ℕ) (hj : j∈J) : 0<g (s j) := by
    have h := Finset.single_le_sum (f := fun b => if s b=s j then q b else 0)
      (fun b hb => by split <;> [exact (hq b hb).le; rfl]) hj
    rw [hg (s j)]
    exact (hq j hj).trans_le (by simpa using h)
  have hpnon (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : 0≤P i j := by
    dsimp [P]
    split
    · exact div_nonneg (mul_nonneg (hp i hi).le (hq j hj).le) (hgR i hi).le
    · rfl
  have row (i : ℕ) (hi : i∈I) : ∑ j∈J,P i j=p i := by
    calc
      _ = ∑ j∈J,(p i/g (r i))*(if s j=r i then q j else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : r i=s j
        · simp only [P,if_pos h,if_pos h.symm]; ring
        · simp [P,h,Ne.symm h]
      _ = _ := by rw [← Finset.mul_sum, ←hg]; field_simp [(hgR i hi).ne']
  have col (j : ℕ) (hj : j∈J) : ∑ i∈I,P i j=q j := by
    calc
      _ = ∑ i∈I,(q j/g (s j))*(if r i=s j then p i else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : r i=s j
        · simp only [P,if_pos h]; rw [h]; ring
        · simp [P,h]
      _ = _ := by
        rw [← Finset.mul_sum]
        change (q j/g (s j))*g (s j)=q j
        field_simp [(hgS j hj).ne']
  have hB (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : 0≤B i j ∧ B i j≤P i j := by
    dsimp [B]
    split <;> exact ⟨by first | exact hpnon i hi j hj | rfl, by first | rfl | exact hpnon i hi j hj⟩
  have hdn (i : ℕ) (hi : i∈I) : 0≤d i :=
    div_nonneg (Finset.sum_nonneg fun j hj => (hB i hi j hj).1) (hp i hi).le
  have hen (j : ℕ) (hj : j∈J) : 0≤e j :=
    div_nonneg (Finset.sum_nonneg fun i hi => (hB i hi j hj).1) (hq j hj).le
  have hBd (i : ℕ) (hi : i∈I) : ∑ j∈J,B i j = p i*d i := by
    dsimp [d]; field_simp [(hp i hi).ne']
  have hBe (j : ℕ) (hj : j∈J) : ∑ i∈I,B i j = q j*e j := by
    dsimp [e]; field_simp [(hq j hj).ne']
  have hm1 : m≤1 := by
    calc
      m ≤ ∑ i∈I, ∑ j∈J, P i j := Finset.sum_le_sum (fun i hi =>
        Finset.sum_le_sum (fun j hj => (hB i hi j hj).2))
      _ = 1 := by
        calc
          _ = ∑ i∈I,p i := Finset.sum_congr rfl row
          _ = _ := hp1
  let D (i j : ℕ) := m+d i+e j
  have hD (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : 0<D i j := by
    dsimp [D]
    linarith [hdn i hi,hen j hj]
  let H (i j : ℕ) := B i j / D i j
  let u (i : ℕ) := ∑ j∈J,H i j
  let v (j : ℕ) := ∑ i∈I,H i j
  have hH (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : 0≤H i j :=
    div_nonneg (hB i hi j hj).1 (hD i hi j hj).le
  have hu (i : ℕ) (hi : i∈I) : 0≤u i ∧ u i≤p i := by
    refine ⟨Finset.sum_nonneg (fun j hj => hH i hi j hj),?_⟩
    have hpos : 0 < m+d i := by linarith [hdn i hi]
    calc
      u i ≤ ∑ j∈J,B i j/(m+d i) := by
        apply Finset.sum_le_sum
        intro j hj
        exact div_le_div_of_nonneg_left (hB i hi j hj).1 hpos (by dsimp [D]; linarith [hen j hj])
      _ = (p i*d i)/(m+d i) := by rw [←Finset.sum_div,hBd i hi]
      _ ≤ p i := (div_le_iff₀ hpos).mpr (by nlinarith only [mul_nonneg (hp i hi).le hm.le])
  have hv (j : ℕ) (hj : j∈J) : 0≤v j ∧ v j≤q j := by
    refine ⟨Finset.sum_nonneg (fun i hi => hH i hi j hj),?_⟩
    have hpos : 0 < m+e j := by linarith [hen j hj]
    calc
      v j ≤ ∑ i∈I,B i j/(m+e j) := by
        apply Finset.sum_le_sum
        intro i hi
        exact div_le_div_of_nonneg_left (hB i hi j hj).1 hpos (by dsimp [D]; linarith [hdn i hi])
      _ = (q j*e j)/(m+e j) := by rw [←Finset.sum_div,hBe j hj]
      _ ≤ q j := (div_le_iff₀ hpos).mpr (by nlinarith only [mul_nonneg (hq j hj).le hm.le])
  have hHoff (i j : ℕ) (h : r i≠s j) : H i j=0 := by
    simp [H,B,P,h]
  have hHno (i j : ℕ) (he : ¬E i j) : H i j=0 := by simp [H,B,he]
  let h (t : ℕ) := ∑ i∈I, if r i=t then u i else 0
  have hlabel (t : ℕ) : h t=∑ j∈J, if s j=t then v j else 0 := by
    calc
      h t = ∑ i∈I,∑ j∈J, if r i=t then H i j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases he : r i=t <;> simp [he,u]
      _ = ∑ i∈I,∑ j∈J, if s j=t then H i j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : r i=s j
        · rw [he]
        · simp [hHoff i j he]
      _ = ∑ j∈J,∑ i∈I, if s j=t then H i j else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : s j=t <;> simp [he,v]
  have hh (t : ℕ) : 0≤h t ∧ h t≤g t := by
    refine ⟨Finset.sum_nonneg (fun i hi => by split <;> [exact (hu i hi).1;rfl]),?_⟩
    apply Finset.sum_le_sum
    intro i hi
    by_cases he : r i=t <;> simp [he,(hu i hi).2]
  have hrowW (i : ℕ) (hi : i∈I) (w : ℕ→ℝ) :
      ∑ j∈J,P i j*(w j/q j) = (p i/g (r i))*(∑ j∈J,if s j=r i then w j else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases he : r i=s j
    · simp only [P,if_pos he,if_pos he.symm]
      field_simp [(hq j hj).ne']
    · simp [P,he,Ne.symm he]
  have hcolW (j : ℕ) (hj : j∈J) (w : ℕ→ℝ) :
      ∑ i∈I,P i j*(w i/p i) = (q j/g (s j))*(∑ i∈I,if r i=s j then w i else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases he : r i=s j
    · simp only [P,if_pos he]
      rw [he]
      field_simp [(hp i hi).ne']
    · simp [P,he]
  let Q (i j : ℕ) :=
    (H i j + P i j*(1-u i/p i)+P i j*(1-v j/q j)+P i j*(h (r i)/g (r i)))/2
  have hQeq (i j : ℕ) : Q i j = P i j +
      (H i j - P i j*(u i/p i) - P i j*(v j/q j) + P i j*(h (r i)/g (r i)))/2 := by
    dsimp only [Q]; ring
  have hQrow (i : ℕ) (hi : i∈I) : ∑ j∈J,Q i j=p i := by
    simp_rw [hQeq]
    rw [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    rw [←Finset.sum_mul,hrowW i hi v,←hlabel,←Finset.sum_mul]
    simp only [row i hi]
    change p i+(u i-p i*(u i/p i)-(p i/g (r i))*h (r i)+p i*(h (r i)/g (r i)))/2=p i
    field_simp [(hp i hi).ne',(hgR i hi).ne']
    <;> ring
  have hQcol (j : ℕ) (hj : j∈J) : ∑ i∈I,Q i j=q j := by
    have hh' : ∑ i∈I,P i j*(h (r i)/g (r i)) = q j*(h (s j)/g (s j)) := by
      rw [←col j hj,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : r i=s j
      · rw [he]
      · simp [P,he]
    simp_rw [hQeq]
    rw [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    rw [hcolW j hj u,←Finset.sum_mul,hh']
    simp only [col j hj]
    change q j+(v j-(q j/g (s j))*h (s j)-q j*(v j/q j)+q j*(h (s j)/g (s j)))/2=q j
    field_simp [(hq j hj).ne',(hgS j hj).ne']
    <;> ring
  have hQbounds (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) :
      H i j/2≤Q i j ∧ Q i j≤(H i j+3*P i j)/2 := by
    have ur : 0≤u i/p i ∧ u i/p i≤1 :=
      ⟨div_nonneg (hu i hi).1 (hp i hi).le,(div_le_one (hp i hi)).mpr (hu i hi).2⟩
    have vr : 0≤v j/q j ∧ v j/q j≤1 :=
      ⟨div_nonneg (hv j hj).1 (hq j hj).le,(div_le_one (hq j hj)).mpr (hv j hj).2⟩
    have hr : 0≤h (r i)/g (r i) ∧ h (r i)/g (r i)≤1 :=
      ⟨div_nonneg (hh (r i)).1 (hgR i hi).le,(div_le_one (hgR i hi)).mpr (hh (r i)).2⟩
    have pn := hpnon i hi j hj
    have h1 := mul_nonneg pn (sub_nonneg.mpr ur.2)
    have h2 := mul_nonneg pn (sub_nonneg.mpr vr.2)
    have h3 := mul_nonneg pn hr.1
    have h4 := mul_le_mul_of_nonneg_left (show 1-u i/p i≤1 by linarith [ur.1]) pn
    have h5 := mul_le_mul_of_nonneg_left (show 1-v j/q j≤1 by linarith [vr.1]) pn
    have h6 := mul_le_mul_of_nonneg_left hr.2 pn
    dsimp only [Q]
    constructor <;> linarith only [h1,h2,h3,h4,h5,h6]
  have hcomp (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : m*H i j≤P i j := by
    have ht : m≤D i j := by dsimp [D]; linarith [hdn i hi,hen j hj]
    calc
      m*H i j ≤ D i j*H i j := mul_le_mul_of_nonneg_right ht (hH i hi j hj)
      _ = B i j := by dsimp [H]; field_simp [(hD i hi j hj).ne']
      _ ≤ P i j := (hB i hi j hj).2
  refine ⟨Q,hQrow,hQcol,?_,?_⟩
  · intro i hi j hj
    have hb := hQbounds i hi j hj
    have h1 := mul_le_mul_of_nonneg_left hb.2 hm.le
    have h2 := mul_le_mul_of_nonneg_right hm1 (hpnon i hi j hj)
    refine ⟨(by linarith [hb.1,hH i hi j hj]), by nlinarith only [h1,h2,hcomp i hi j hj],?_⟩
    intro he
    rw [hHno i j he] at hb
    linarith [hb.2]
  · have hsq : (∑ i∈I,∑ j∈J,B i j)^2 ≤ (∑ i∈I,∑ j∈J,H i j)*
        (∑ i∈I,∑ j∈J,B i j*D i j) := by
      simp only [←Finset.sum_product']
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro z hz
        obtain ⟨hi,hj⟩ := Finset.mem_product.mp hz
        exact hH z.1 hi z.2 hj
      · intro z hz
        obtain ⟨hi,hj⟩ := Finset.mem_product.mp hz
        exact mul_nonneg (hB z.1 hi z.2 hj).1 (hD z.1 hi z.2 hj).le
      · intro z hz
        obtain ⟨hi,hj⟩ := Finset.mem_product.mp hz
        apply le_of_eq
        dsimp [H]
        field_simp [(hD z.1 hi z.2 hj).ne']
        <;> ring
    have hd' : ∑ i∈I,∑ j∈J,B i j*d i = ∑ i∈I,p i*(d i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_mul,hBd i hi]
      ring
    have he' : ∑ i∈I,∑ j∈J,B i j*e j = ∑ j∈J,q j*(e j)^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.sum_mul,hBe j hj]
      ring
    have hsum : ∑ i∈I,∑ j∈J,B i j*D i j = m^2+V := by
      simp only [D,mul_add,Finset.sum_add_distrib]
      rw [hd',he']
      simp_rw [←Finset.sum_mul]
      change m*m+(∑ i∈I,p i*(d i)^2)+(∑ j∈J,q j*(e j)^2)=m^2+V
      dsimp only [V]; ring
    rw [hsum] at hsq
    have hsumQ : (∑ i∈I,∑ j∈J,H i j)≤2*(∑ i∈I,∑ j∈J,if E i j then Q i j else 0) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases he : E i j
      · rw [if_pos he]
        linarith [(hQbounds i hi j hj).1]
      · rw [if_neg he,hHno i j he,mul_zero]
    have hpos : 0 ≤ m^2+V := by
      apply add_nonneg (sq_nonneg _)
      exact add_nonneg (Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi).le (sq_nonneg _)))
        (Finset.sum_nonneg (fun j hj => mul_nonneg (hq j hj).le (sq_nonneg _)))
    calc
      m^2 ≤ (∑ i∈I,∑ j∈J,H i j)*(m^2+V) := hsq
      _ ≤ (2*(∑ i∈I,∑ j∈J,if E i j then Q i j else 0))*(m^2+V) :=
        mul_le_mul_of_nonneg_right hsumQ hpos
      _ = _ := by ring
