#!/usr/bin/env python3
import os
import re
import sys

def strip_comments_and_strings(content):
    result = []
    i = 0
    n = len(content)
    state = "NORMAL"
    nesting_depth = 0
    
    while i < n:
        if state == "NORMAL":
            if i + 1 < n and content[i:i+2] == "--":
                state = "LINE_COMMENT"
                i += 2
            elif i + 2 < n and content[i:i+3] == "///":
                state = "LINE_COMMENT"
                i += 3
            elif i + 1 < n and content[i:i+2] == "/-":
                state = "BLOCK_COMMENT"
                nesting_depth = 1
                i += 2
            elif content[i] == '"':
                state = "STRING"
                i += 1
            else:
                result.append(content[i])
                i += 1
        elif state == "LINE_COMMENT":
            if content[i] == '\n':
                state = "NORMAL"
                result.append('\n')
            i += 1
        elif state == "BLOCK_COMMENT":
            if i + 1 < n and content[i:i+2] == "-/":
                nesting_depth -= 1
                if nesting_depth == 0:
                    state = "NORMAL"
                    result.append(' ')
                i += 2
            elif i + 1 < n and content[i:i+2] == "/-":
                nesting_depth += 1
                i += 2
            else:
                if content[i] == '\n':
                    result.append('\n')
                i += 1
        elif state == "STRING":
            if content[i] == '\\':
                i += 2
            elif content[i] == '"':
                state = "NORMAL"
                result.append('""')
                i += 1
            else:
                if content[i] == '\n':
                    result.append('\n')
                i += 1
    return "".join(result)

def scan_file(filepath):
    try:
        with open(filepath, 'r', encoding='utf-8') as f:
            content = f.read()
    except Exception as e:
        print(f"Error reading {filepath}: {e}")
        return []

    stripped = strip_comments_and_strings(content)
    
    # List of forbidden tokens
    forbidden = ['sorry', 'admit', 'axiom', 'constant', 'unsafe', 'implemented_by', 'extern', 'opaque']
    pattern = re.compile(r'\b(' + '|'.join(forbidden) + r')\b')
    
    violations = []
    lines = stripped.split('\n')
    for idx, line in enumerate(lines, 1):
        for match in pattern.finditer(line):
            token = match.group(1)
            violations.append((idx, token))
    return violations

def main():
    target_dirs = [
        "HamSandwich/SphereOddDegree",
        "HamSandwich/Theorems",
        "Audit",
        "test"
    ]
    
    has_violations = False
    
    for target in target_dirs:
        if not os.path.exists(target):
            continue
        if os.path.isfile(target):
            if target.endswith(".lean"):
                violations = scan_file(target)
                if violations:
                    has_violations = True
                    for line_num, token in violations:
                        print(f"VIOLATION: {target}:{line_num} contains active forbidden token '{token}'")
        else:
            for dirpath, dirnames, filenames in os.walk(target):
                dirnames[:] = [d for d in dirnames if d not in {".lake", ".git", "lake-packages"}]
                
                for filename in filenames:
                    if filename.endswith(".lean"):
                        filepath = os.path.join(dirpath, filename)
                        violations = scan_file(filepath)
                        if violations:
                            has_violations = True
                            for line_num, token in violations:
                                print(f"VIOLATION: {filepath}:{line_num} contains active forbidden token '{token}'")
                                
    if has_violations:
        sys.exit(1)
    else:
        print("Success: No active placeholders or unsafe elements found in final cone.")
        sys.exit(0)

if __name__ == "__main__":
    main()
