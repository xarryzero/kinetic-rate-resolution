"""Independent exact verification of finite-band examples. Optional SMT cross-check."""
import argparse
import json
from pathlib import Path

from verify_candidate import check


def run(with_smt):
    folder = Path(__file__).resolve().parent
    examples = {"example_union":"1/2", "example_infinity":"2/5", "example_sparse":"3/7"}
    results = {}
    if with_smt:
        from solve_bands import solve
    for name, expected in examples.items():
        data = json.loads((folder / (name+".json")).read_text(encoding="utf-8"))
        result = check(data)
        assert result["lower"] == result["upper"] == expected
        results[name] = {"sturm":result}
        if with_smt and name != "example_sparse":
            bare = {k:v for k,v in data.items() if k!="certificate"}
            independent = solve(bare,8,30000,True)
            assert independent["lower"] == independent["upper"] == expected
            results[name]["real_arithmetic"] = independent
    if with_smt:
        cases = {
            "degree_three_missing_second_moment":
                ({"domain":[0,1],"targets":[["1/2","1/2"]],
                  "bands":[[1,"1/2","1/2"],[3,"1/8","1/8"]]}, "1"),
            "empty_target_no_readings":({"domain":[0,1],"targets":[],"bands":[]}, "0"),
            "nonempty_target_no_readings":({"domain":[0,1],"targets":[[1,1]],"bands":[]}, "1"),
            "infeasible_readings":({"domain":[0,1],"targets":[[1,1]],
                                    "bands":[[1,"3/4","3/4"],[2,0,0]]}, None)}
        for name, (data, expected) in cases.items():
            result = solve(data,4,10000,True)
            if expected is None:
                assert result["status"]=="infeasible"
            else:
                assert result["lower"]==result["upper"]==expected
            results[name] = result
    return results


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smt",action="store_true")
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    report=json.dumps(run(args.smt),indent=2)+"\n"
    if args.output:
        args.output.write_text(report,encoding="utf-8")
    else:
        print(report,end="")
