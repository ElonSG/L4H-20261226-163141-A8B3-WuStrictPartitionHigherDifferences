fn partition_counts(max_input: usize) -> Vec<i128> {
    let mut counts = vec![0_i128; max_input + 1];
    counts[0] = 1;
    for part in 1..=max_input {
        for input in (part..=max_input).rev() {
            counts[input] = counts[input].checked_add(counts[input - part]).unwrap();
        }
    }
    counts
}

fn paired_starts(order: usize, last_start: usize) -> Vec<usize> {
    let max_input = last_start + order;
    let mut pentagonal = vec![false; max_input + 1];
    pentagonal[0] = true;
    for index in 1.. {
        let lower = index * (3 * index - 1) / 2;
        if lower > max_input {
            break;
        }
        pentagonal[lower] = true;
        let upper = lower + index;
        if upper <= max_input {
            pentagonal[upper] = true;
        }
    }
    (0..=last_start)
        .filter(|&start| pentagonal[start] && pentagonal[start + order])
        .collect()
}

fn main() {
    for exponent in 1..=4 {
        let order = 1_usize << exponent;
        let t = 2 * order;
        let early = ((t - 3).pow(2) - 1) / 24;
        let late = ((3 * t - 1).pow(2) - 1) / 24;
        let last_checked = late + 1;
        let paired = paired_starts(order, last_checked);
        assert_eq!(paired, [early, late]);

        let mut differences = partition_counts(last_checked + order);
        for _ in 0..order {
            for input in 0..differences.len() - 1 {
                differences[input] = differences[input + 1].checked_sub(differences[input]).unwrap();
            }
            differences.pop();
        }
        assert_eq!(differences[early] % 2, 0);
        assert_eq!(differences[late] % 2, 0);
        println!(
            "order {order}, starts scanned 0..={last_checked}, pentagonal pairs \
             ({early}, {}) and ({late}, {}), exact differences {} and {}",
            early + order, late + order, differences[early], differences[late],
        );
    }
}
