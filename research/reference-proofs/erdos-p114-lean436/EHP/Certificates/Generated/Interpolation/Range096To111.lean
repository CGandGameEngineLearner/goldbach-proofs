module

public import EHP.Certificates.FiniteInterpolationData

@[expose] public section
namespace EHP.Certificates.Interpolation

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def row96 : InterpolationRow :=
  ⟨16, 309/500, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 430849, 623907, 602315, 436103, 252606, 121932, 50448, 18263, 5877, 1702, 448, 108, 24, 5, 1]⟩

theorem checked96 : row96.valid 96 := by
  decide +kernel

def row97 : InterpolationRow :=
  ⟨17, 591/1000, 3/20, 7/50, 1/25, 1, 217/1000, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked97 : row97.valid 97 := by
  decide +kernel

def row98 : InterpolationRow :=
  ⟨17, 593/1000, 3/20, 7/50, 1/25, 1, 217/1000, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked98 : row98.valid 98 := by
  decide +kernel

def row99 : InterpolationRow :=
  ⟨17, 149/250, 3/20, 7/50, 1/25, 1, 217/1000, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked99 : row99.valid 99 := by
  decide +kernel

def row100 : InterpolationRow :=
  ⟨17, 599/1000, 3/20, 7/50, 1/25, 1, 27/125, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked100 : row100.valid 100 := by
  decide +kernel

def row101 : InterpolationRow :=
  ⟨17, 601/1000, 3/20, 7/50, 1/25, 1, 27/125, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked101 : row101.valid 101 := by
  decide +kernel

def row102 : InterpolationRow :=
  ⟨17, 151/250, 3/20, 7/50, 1/25, 1, 27/125, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked102 : row102.valid 102 := by
  decide +kernel

def row103 : InterpolationRow :=
  ⟨17, 607/1000, 3/20, 7/50, 1/25, 1, 27/125, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked103 : row103.valid 103 := by
  decide +kernel

def row104 : InterpolationRow :=
  ⟨17, 609/1000, 3/20, 7/50, 1/25, 1, 27/125, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked104 : row104.valid 104 := by
  decide +kernel

def row105 : InterpolationRow :=
  ⟨17, 153/250, 3/20, 7/50, 1/25, 1, 27/125, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked105 : row105.valid 105 := by
  decide +kernel

def row106 : InterpolationRow :=
  ⟨17, 123/200, 3/20, 7/50, 1/25, 1, 27/125, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked106 : row106.valid 106 := by
  decide +kernel

def row107 : InterpolationRow :=
  ⟨17, 309/500, 3/20, 7/50, 1/25, 1, 27/125, 1208925819614629174706176, #[0, 2254623, 3264896, 3151908, 2282122, 1321887, 638070, 263995, 95572, 30755, 8907, 2345, 566, 126, 26, 5, 1]⟩

theorem checked107 : row107.valid 107 := by
  decide +kernel

def row108 : InterpolationRow :=
  ⟨18, 591/1000, 3/20, 7/50, 1/25, 1, 43/200, 1208925819614629174706176, #[0, 12535769, 18152917, 17524701, 12688669, 7349732, 3547690, 1467821, 531384, 170998, 49524, 13039, 3147, 701, 145, 28, 5, 1]⟩

theorem checked108 : row108.valid 108 := by
  decide +kernel

def row109 : InterpolationRow :=
  ⟨18, 297/500, 3/20, 7/50, 1/25, 1, 43/200, 1208925819614629174706176, #[0, 12535769, 18152917, 17524701, 12688669, 7349732, 3547690, 1467821, 531384, 170998, 49524, 13039, 3147, 701, 145, 28, 5, 1]⟩

theorem checked109 : row109.valid 109 := by
  decide +kernel

def row110 : InterpolationRow :=
  ⟨18, 149/250, 3/20, 7/50, 1/25, 1, 43/200, 1208925819614629174706176, #[0, 12535769, 18152917, 17524701, 12688669, 7349732, 3547690, 1467821, 531384, 170998, 49524, 13039, 3147, 701, 145, 28, 5, 1]⟩

theorem checked110 : row110.valid 110 := by
  decide +kernel

def row111 : InterpolationRow :=
  ⟨18, 299/500, 3/20, 7/50, 1/25, 1, 43/200, 1208925819614629174706176, #[0, 12535769, 18152917, 17524701, 12688669, 7349732, 3547690, 1467821, 531384, 170998, 49524, 13039, 3147, 701, 145, 28, 5, 1]⟩

theorem checked111 : row111.valid 111 := by
  decide +kernel

theorem rows096To111 (n : ℕ) (hlo : 96≤n) (hhi : n≤111) :
    ∃ w : InterpolationRow, w.valid n := by
  interval_cases n
  · exact ⟨row96, checked96⟩
  · exact ⟨row97, checked97⟩
  · exact ⟨row98, checked98⟩
  · exact ⟨row99, checked99⟩
  · exact ⟨row100, checked100⟩
  · exact ⟨row101, checked101⟩
  · exact ⟨row102, checked102⟩
  · exact ⟨row103, checked103⟩
  · exact ⟨row104, checked104⟩
  · exact ⟨row105, checked105⟩
  · exact ⟨row106, checked106⟩
  · exact ⟨row107, checked107⟩
  · exact ⟨row108, checked108⟩
  · exact ⟨row109, checked109⟩
  · exact ⟨row110, checked110⟩
  · exact ⟨row111, checked111⟩

end EHP.Certificates.Interpolation
