import Conjectures.TriangleLogSaving.Gw08.Survive
import Conjectures.TriangleLogSaving.Gw08.Abundant
import Conjectures.TriangleLogSaving.Gw08.Bulk
import Conjectures.TriangleLogSaving.Gw08.Trim
import Conjectures.TriangleLogSaving.Gw08.Offsets
import Conjectures.TriangleLogSaving.Gw08.Params

theorem Conjectures.TriangleLogSaving.Gw08 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
let shift := fun (P : Finset ℕ) (t : ℕ) => P.image (fun x => x+t)
let cong := fun S T : Finset ℕ => ∃ a : ℤ, ∃ s : ℤ,
   (s=1 ∨ s= -1) ∧ (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))
let block := fun (q s : ℕ) (X : Finset ℕ) (V : Finset ℕ) =>
    let K := X ∪ shift X (2*q+s)
    let S := K ∪ shift X (q+s)
    let T := K ∪ shift X q
    0 < q ∧ n < 8*s ∧ 5*s < n ∧ 2*m ∣ s ∧
    (S ∪ T).card = 4*X.card ∧ S ∪ T ⊆ V ∧ ¬ cong S T ∧
    Disjoint A S ∧ (∀ x ∈ X, ∀ a ∈ A, a % m=(x+q) % m → a=x+q)
(∃ q s : ℕ, ∃ X : Finset ℕ, block q s X U ∧
  (n:ℝ) ≤ (X.card:ℝ)*L^((2:ℝ)+ε) ∧
  (n:ℝ) ≤ ((A ∩ shift X q).card:ℝ)*L^((3:ℝ)+ε)) ∧
(∀ q s : ℕ, ∀ X : Finset ℕ, block q s X U →
  (X.card:ℝ)*L^((2:ℝ)-ε) ≤ n ∧
  ((A ∩ shift X q).card:ℝ)*L^((3:ℝ)-ε) ≤ n)) := by
  intro ε he
  obtain ⟨C,hC,hB⟩ := ReflectP.bulk
  obtain ⟨K,hK,hA⟩ := ReflectP.abundant
  have hl : Filter.Eventually (fun n : ℕ => 1 ≤ Real.sqrt (Real.log n)) Filter.atTop :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually (Filter.eventually_ge_atTop 1)
  suffices h : Filter.Eventually (fun n : ℕ => Even n →
      (∃ q s : ℕ, ∃ X : Finset ℕ, ReflectP.block n q s X ∧
        (n:ℝ) ≤ (X.card:ℝ)*(Real.log n)^((2:ℝ)+ε) ∧
        (n:ℝ) ≤ ((ReflectP.A n ∩ ReflectP.shift X q).card:ℝ)*(Real.log n)^((3:ℝ)+ε)) ∧
      (∀ q s : ℕ, ∀ X : Finset ℕ, ReflectP.block n q s X →
        (X.card:ℝ)*(Real.log n)^((2:ℝ)-ε) ≤ n ∧
        ((ReflectP.A n ∩ ReflectP.shift X q).card:ℝ)*(Real.log n)^((3:ℝ)-ε) ≤ n)) Filter.atTop by
    obtain ⟨n₀,hn⟩ := Filter.eventually_atTop.mp h
    exact ⟨n₀, fun n hn₀ _ => hn n hn₀⟩
  filter_upwards [ReflectP.params, ReflectP.upper ε he, hB, hA, hl, ReflectP.lose,
    ReflectP.survive C hC 2 ε he, ReflectP.survive K hK 3 ε he] with n hp hu hb ha hL hr h2 h3
  intro hn
  obtain ⟨q,s,hp,hm,hm'⟩ := hp hn
  obtain ⟨T,ht,ht1,ht2⟩ := ReflectP.offsets n q s hp hm hm' hL
  have hs (d : ℤ) (hd : d ∈ T) :=
    hr q s hp d (ht1 d hd).1 (ht1 d hd).2.1 (ht1 d hd).2.2
  obtain ⟨hc,hm2⟩ := h2 T (ReflectP.base n q s) (ReflectP.clean n q s) ht ht2
    (hb q s hp) (by intro d hd; norm_num; convert (hs d hd).1 using 1; norm_num)
  have hh := h3 T (ReflectP.hits q (ReflectP.base n q s))
    (ReflectP.hits q (ReflectP.clean n q s)) ht (by
      intro x hx hy
      obtain ⟨hx,hq⟩ := Finset.mem_filter.mp hx
      exact ht2 x hx (fun h => hy (Finset.mem_filter.mpr ⟨h,hq⟩))) (ha q s hp)
    (by intro d hd; norm_num; convert (hs d hd).2 using 1; norm_num)
  obtain ⟨X,hx,hx1,hx2⟩ := ReflectP.trim n q s hp hc
  exact ⟨⟨q,s,X,hx,by simpa using hm2 _ hx1,by simpa using hh.2 _ hx2⟩,hu⟩
