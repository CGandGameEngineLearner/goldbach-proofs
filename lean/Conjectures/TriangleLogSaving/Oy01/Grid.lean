import Conjectures.TriangleLogSaving.Oy01.Config
namespace OY1
open F Finset F.Entry
open scoped Classical
namespace SafeQuads

abbrev Node := ℕ × ℕ
def poolIds : List ℕ := [4690, 2672, 1848, 1856, 849, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 2321, 2322, 2323, 2324, 2733, 3085, 3095, 3090, 3091, 3092, 3093, 3096, 3097, 3098, 3099, 3419, 3516, 3517, 3518, 3519, 3522, 3523, 3524, 4470, 4471, 4472, 4473, 4474, 4475, 4476, 4477, 4478, 4219, 4220, 4221, 4222, 4223, 4224, 4225, 4226, 4117]
def nodes (k : ℕ) : List Node :=
  (((List.range 175).filter fun i => decide (i ∉ L)).map fun i => (F.code i,42)) ++
    ([(word k 0,42),(word k 1,42)] ++
      (poolIds.map fun i => (smallCode i,color i)))

def step (a b : Node) : Bool := (a.2 == 42 || a.2 != b.2) && EdgeBound.adj a.1 b.1

def forward (a b : Node) : Bool := decide (a.1 ≤ b.1) && step a b

def blocks (ns : List Node) : List (Finset Node) :=
  ns.flatMap fun a =>
    let nb := ns.filter (forward a)
    nb.flatMap fun b =>
      let nc := nb.filter (forward b)
      nc.flatMap fun c => (nc.filter (forward c)).map fun d => {a,b,c,d}

def codes (S : Finset Node) := S.image Prod.fst
end SafeQuads
end OY1
