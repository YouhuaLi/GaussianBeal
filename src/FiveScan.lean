import FiveGrid0
import FiveGrid1
import FiveGrid2
import FiveGrid3
namespace Quint

def gs := grid0 ++ grid1 ++ grid2 ++ grid3

theorem ok : gs.all (valid bs) = true := by
  simp only [gs,List.all_append,ok0,ok1,ok2,ok3,Bool.and_true]

def distance (i : Nat) := (i-70)+(70-i)
def examine (n x y : Nat) :=
  let v := (distance x)^2+(distance y)^2
  decide (v < 2) || decide (2^82 ≤ v^n) || scan x y n bs (2^192-1) gs

def square (n r : Nat) (l count : Nat) :=
  spanB (fun x => spanB (examine n x) (70-r) (2*r+1)) l count

def radius : Nat → Nat
  | 11 => 13
  | 13 => 8
  | 17 => 5
  | 19 => 4
  | 23 => 3
  | 29 => 2
  | 31 => 2
  | 37 => 2
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | 61 => 1
  | 67 => 1
  | 71 => 1
  | 73 => 1
  | 79 => 1
  | _ => 0

def checked (n : Nat) :=
  let r := radius n
  !eligible n || (decide (r ≤ 70) && decide (2^82 ≤ (r+1)^(2*n)) &&
    square n r (70-r) (2*r+1))
end Quint
