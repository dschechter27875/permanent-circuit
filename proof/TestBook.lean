import WitnessArith
namespace Permanent.Exact
set_option maxRecDepth 8192
def witness : Book := readBook (include_str "anchors.txt")
set_option maxHeartbeats 8000000 in
theorem numeric : accept witness = true := by native_decide
#print axioms numeric
end Permanent.Exact
