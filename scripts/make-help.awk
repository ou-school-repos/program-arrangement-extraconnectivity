BEGIN {
    FS = ":.*##H "
}

function ends_with_backslash(text, trimmed) {
    trimmed = text
    sub(/[ \t]+$/, "", trimmed)
    return substr(trimmed, length(trimmed)) == "\\"
}

function emit(target, doc) {
    category = "General"

    if (doc ~ /^@/) {
        separator = index(doc, " ")
        if (separator > 0) {
            category = substr(doc, 2, separator - 2)
            doc = substr(doc, separator + 1)
        }
    }

    if (length(target) > max)
        max = length(target)
    targets[++count] = target
    docs[count] = doc
    categories[count] = category
}

/^[^[:space:]#][^:]*:/ && $0 !~ /@awk.*##H/ {
    if ($0 ~ /##H/)
        emit($1, $2)
    else if (ends_with_backslash($0)) {
        split($0, parts, ":")
        pending_target = parts[1]
        in_continuation = 1
        next
    }
    in_continuation = 0
    next
}

in_continuation && /^[[:space:]]/ && $0 !~ /@awk.*##H/ {
    if ($0 ~ /##H/)
        emit(pending_target, substr($0, index($0, "##H ") + 4))
    in_continuation = ends_with_backslash($0)
    next
}

{
    in_continuation = 0
}

END {
    last_category = ""
    for (i = 1; i <= count; ++i) {
        if (categories[i] != last_category) {
            printf "\n\033[1;36m%s Commands:\033[0m\n", categories[i]
            last_category = categories[i]
        }
        printf "  \033[1;34m%-*s\033[0m  %s\n", max, targets[i], docs[i]
    }
    print ""
}
