import Law145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable (u : K → GLPoints n K)
def Extended (w : L → GLPoints n L) : Prop :=
  Regular (line L) (fun x => (w x).val) ∧
  (∀ x, w (algebraMap K L x) = extendGL L (u x)) ∧
  w 0 = 1 ∧ ∀ x y, w (x+y) = w x * w y

theorem build [Infinite K] (h0 : u 0 = 1) (hadd : ∀ x y, u (x+y) = u x * u y)
    (hp : ∀ i j, ∃ q : Polynomial K, ∀ x, (u x).val i j = q.eval x) :
    ∃ w : L → GLPoints n L, Extended u w := by
  choose P he using hp
  let g : L → Mat n L := fun x i j => ((P i j).map (algebraMap K L)).eval x
  have hg : Regular (line L) g := fun i j => ⟨(P i j).map (algebraMap K L),fun x => rfl⟩
  have e (x : K) : g (algebraMap K L x) = (extendGL L (u x)).val := by
    apply Matrix.ext
    intro i j
    change ((P i j).map _).eval _ = algebraMap K L ((u x).val i j)
    rw [he,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  have gz : g 0 = 1 := by simpa only [map_zero,h0,map_one,Units.val_one] using e 0
  have law : ∀ x y, g (x+y) = g x * g y := by
    apply add_law (K := K) g hg
    intro x y
    rw [← map_add,e,e,e,hadd,map_mul,Units.val_mul]
  let w : L → GLPoints n L := fun x => ⟨g x,g (-x),
    by rw [← law,add_neg_cancel,gz],by rw [← law,neg_add_cancel,gz]⟩
  exact ⟨w,hg,fun x => Units.ext (e x),Units.ext gz,fun x y => Units.ext (law x y)⟩

#print axioms build
