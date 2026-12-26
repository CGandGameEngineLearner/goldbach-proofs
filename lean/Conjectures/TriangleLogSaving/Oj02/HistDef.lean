import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Pack
open Alg
def hist : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | n+1, v => ((starting (pivot v)).filter (fun m => fits m v)).flatMap
    (fun m => (permit m).flatMap fun i => (hist n (v ^^^ m)).map (fun d => weight i + d))
end OJ.Pack
